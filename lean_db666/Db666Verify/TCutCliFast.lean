import Db666Verify.TCutVerifyFast

/-!
# TCutCliFast: Native Lean 4 CLI for Kernel-Verified `(T)`-Cut Certification

Parses `.tri` triangle-parity metadata files and `(T)`-cut files (both the rich
`CUT tri=... clause=[...] cycle_nodes=[...] bits=[...]` witness format emitted by
the CEGAR propagator and plain DIMACS clause lines), constructs a `Db666.TCutWitness`
for each cut using an untrusted index/BFS witness finder, and certifies **every** cut
exclusively through the kernel-verified checker `Db666.verifyTCut` (proved sound by
`Db666.verifyTCut_sound` in `Db666Verify/TCutVerifyFast.lean`).

CLI usage:
  `tcut_check_fast --tri <path> --cuts <path> [--max-cuts <N>] [--progress <N>]`
-/

namespace Db666.TCutCliFast

/-! ## 1. Low-Level ASCII Byte Parsing Helpers -/

private def maxSafeVar : Nat := 10000000

@[inline] private def isSpace (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13 || b == 10

@[inline] private def isDigit (b : UInt8) : Bool :=
  b >= 48 && b <= 57

private def skipSpaces (bs : ByteArray) (pos : Nat) : Nat :=
  Id.run do
    let mut i := pos
    let n := bs.size
    while i < n && isSpace (bs.get! i) do
      i := i + 1
    return i

private def readToken (bs : ByteArray) (pos : Nat) : Except String (Option (String × Nat)) :=
  let start := skipSpaces bs pos
  let n := bs.size
  if start >= n then
    .ok none
  else
    let i := Id.run do
      let mut j := start
      while j < n && !isSpace (bs.get! j) do
        j := j + 1
      return j
    match String.fromUTF8? (bs.extract start i) with
    | some tok => .ok (some (tok, i))
    | none => .error "invalid UTF-8 bytes in token"

/-- Check whether `bs` matches `pat` byte-for-byte starting at index `pos`. -/
private def startsWithAt (bs : ByteArray) (pos : Nat) (pat : ByteArray) : Bool :=
  Id.run do
    let m := pat.size
    if pos + m > bs.size then
      return false
    let mut j := 0
    while j < m do
      if bs.get! (pos + j) != pat.get! j then
        return false
      j := j + 1
    return true

/-- Parse a non-negative integer token followed by EOF or a byte satisfying `isDelim`.
    Rejects glued tokens such as `12abc` or `1-1`. -/
private def parseNatWithDelim (bs : ByteArray) (pos : Nat) (isDelim : UInt8 → Bool) :
    Option (Nat × Nat) :=
  Id.run do
    let start := skipSpaces bs pos
    let n := bs.size
    if start >= n || !isDigit (bs.get! start) then
      return none
    let mut i := start
    let mut acc : Nat := 0
    while i < n && isDigit (bs.get! i) do
      acc := acc * 10 + (bs.get! i - 48).toNat
      i := i + 1
    if i < n && !isDelim (bs.get! i) then
      return none
    return some (acc, i)

private def parseNatAt (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  parseNatWithDelim bs pos isSpace

private def parseNatNodeAt (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  parseNatWithDelim bs pos (fun b => isSpace b || b == 93 || b == 45)

/-- Parse a signed integer token followed by EOF or a byte satisfying `isDelim`.
    Strictly rejects `-0`, `+0`, and glued tokens (`1-1`, `12abc`). -/
private def parseIntWithDelim (bs : ByteArray) (pos : Nat) (isDelim : UInt8 → Bool) :
    Option (Int × Nat) :=
  Id.run do
    let start := skipSpaces bs pos
    let n := bs.size
    if start >= n then
      return none
    let mut i := start
    let mut neg := false
    let mut hasSign := false
    let c := bs.get! i
    if c == 45 then -- '-'
      neg := true
      hasSign := true
      i := i + 1
    else if c == 43 then -- '+'
      hasSign := true
      i := i + 1
    if i >= n || !isDigit (bs.get! i) then
      return none
    let mut acc : Nat := 0
    while i < n && isDigit (bs.get! i) do
      acc := acc * 10 + (bs.get! i - 48).toNat
      i := i + 1
    if i < n && !isDelim (bs.get! i) then
      return none
    if hasSign && acc == 0 then
      return none
    let val : Int := if neg then -(Int.ofNat acc) else Int.ofNat acc
    return some (val, i)

private def parseIntAt (bs : ByteArray) (pos : Nat) : Option (Int × Nat) :=
  parseIntWithDelim bs pos isSpace

private def parseIntBracketAt (bs : ByteArray) (pos : Nat) : Option (Int × Nat) :=
  parseIntWithDelim bs pos (fun b => isSpace b || b == 93)

private def intToLit (z : Int) : Except String Db666.Lit :=
  if z > 0 then
    let v := z.toNat
    if v > maxSafeVar then
      .error s!"variable {v} exceeds safety cap {maxSafeVar}"
    else
      .ok ⟨v, true⟩
  else if z < 0 then
    let v := (-z).toNat
    if v > maxSafeVar then
      .error s!"variable {v} exceeds safety cap {maxSafeVar}"
    else
      .ok ⟨v, false⟩
  else
    .error "literal 0 is invalid"

/-- Find the first occurrence of ASCII substring `pat` in `bs` starting at `pos`,
    returning the byte index immediately *after* `pat`. -/
private def findAfter (bs : ByteArray) (pat : ByteArray) (pos : Nat := 0) : Option Nat :=
  Id.run do
    let n := bs.size
    let m := pat.size
    if m == 0 then
      return some pos
    if pos + m > n then
      return none
    let limit := n - m
    let mut i := pos
    while i <= limit do
      let mut j := 0
      while j < m && bs.get! (i + j) == pat.get! j do
        j := j + 1
      if j == m then
        return some (i + m)
      i := i + 1
    return none

/-! ## 2. Triangle Metadata & Untrusted Index Structures -/

/-- Parsed triangle parity graph paired with an untrusted undirected adjacency array
    for fast witness lookup and BFS odd-cycle discovery. -/
private structure TriEntry where
  triId : Nat
  numNodes : Nat
  graph : Db666.TriGraph
  adj : Array (Array (Nat × List Db666.TriTerm))
  deriving Inhabited

private structure TriDatabase where
  entries : Array TriEntry
  varToTris : Array (Array Nat)

private def termVars : Db666.TriTerm → List Nat
  | .lit a => [a.var]
  | .xor2 a b => [a.var, b.var]
  | .and2 a b => [a.var, b.var]
  | .xorAnd a b o => [a.var, b.var, o.var]

private def buildTriEntry (triId numNodes : Nat) (edgesRev : List Db666.TriEdge) : TriEntry :=
  Id.run do
    let edges := edgesRev.reverse
    let mut adj : Array (Array (Nat × List Db666.TriTerm)) := Array.replicate numNodes #[]
    for e in edges do
      adj := adj.modify e.u (fun arr => arr.push (e.v, e.terms))
      if e.u != e.v then
        adj := adj.modify e.v (fun arr => arr.push (e.u, e.terms))
    return { triId, numNodes, graph := edges, adj }

private def buildVarIndex (entries : Array TriEntry) : Except String (Array (Array Nat)) := do
  let mut maxVar : Nat := 0
  for entry in entries do
    for e in entry.graph do
      for t in e.terms do
        for v in termVars t do
          if v > maxVar then maxVar := v
  if maxVar > maxSafeVar then
    throw s!"max variable {maxVar} in .tri exceeds safety cap {maxSafeVar}"
  let mut varToTris : Array (Array Nat) := Array.replicate (maxVar + 1) #[]
  for entry in entries do
    let tid := entry.triId
    for e in entry.graph do
      for t in e.terms do
        for v in termVars t do
          varToTris := varToTris.modify v fun arr =>
            if arr.size > 0 && arr.back! == tid then arr else arr.push tid
  return varToTris

/-! ## 3. `.tri` File Parser -/

private def parseTriEdgeLine (bs : ByteArray) (pos0 : Nat) (numNodes : Nat) (lineNo : Nat) :
    Except String Db666.TriEdge := do
  let (u, p1) ← match parseNatAt bs pos0 with
    | some r => .ok r
    | none => .error s!".tri line {lineNo}: missing or invalid edge u_node"
  let (v, p2) ← match parseNatAt bs p1 with
    | some r => .ok r
    | none => .error s!".tri line {lineNo}: missing or invalid edge v_node"
  if u >= numNodes || v >= numNodes then
    throw s!".tri line {lineNo}: edge nodes ({u}, {v}) out of range for TRI num_nodes={numNodes}"
  let (nTerms, p3) ← match parseNatAt bs p2 with
    | some r => .ok r
    | none => .error s!".tri line {lineNo}: missing or invalid n_terms"
  let mut p := p3
  let mut termsRev : List Db666.TriTerm := []
  for _ in [:nTerms] do
    let (kind, pk) ← match readToken bs p with
      | .ok (some r) => .ok r
      | .ok none => .error s!".tri line {lineNo}: unexpected end of edge terms"
      | .error err => .error s!".tri line {lineNo}: {err}"
    match kind with
    | "L" =>
      let (z1, p') ← match parseIntAt bs pk with
        | some r => .ok r
        | none => .error s!".tri line {lineNo}: missing or invalid literal for L term"
      let l1 ← intToLit z1
      termsRev := .lit l1 :: termsRev
      p := p'
    | "X" =>
      let (z1, p') ← match parseIntAt bs pk with
        | some r => .ok r
        | none => .error s!".tri line {lineNo}: missing or invalid first literal for X term"
      let (z2, p'') ← match parseIntAt bs p' with
        | some r => .ok r
        | none => .error s!".tri line {lineNo}: missing or invalid second literal for X term"
      let l1 ← intToLit z1
      let l2 ← intToLit z2
      termsRev := .xor2 l1 l2 :: termsRev
      p := p''
    | "A" =>
      let (z1, p') ← match parseIntAt bs pk with
        | some r => .ok r
        | none => .error s!".tri line {lineNo}: missing or invalid first literal for A term"
      let (z2, p'') ← match parseIntAt bs p' with
        | some r => .ok r
        | none => .error s!".tri line {lineNo}: missing or invalid second literal for A term"
      let l1 ← intToLit z1
      let l2 ← intToLit z2
      termsRev := .and2 l1 l2 :: termsRev
      p := p''
    | "XA" =>
      let (z1, p') ← match parseIntAt bs pk with
        | some r => .ok r
        | none => .error s!".tri line {lineNo}: missing or invalid first literal for XA term"
      let (z2, p'') ← match parseIntAt bs p' with
        | some r => .ok r
        | none => .error s!".tri line {lineNo}: missing or invalid second literal for XA term"
      let (z3, p''') ← match parseIntAt bs p'' with
        | some r => .ok r
        | none => .error s!".tri line {lineNo}: missing or invalid third literal for XA term"
      let l1 ← intToLit z1
      let l2 ← intToLit z2
      let l3 ← intToLit z3
      termsRev := .xorAnd l1 l2 l3 :: termsRev
      p := p'''
    | other =>
      throw s!".tri line {lineNo}: unknown term kind '{other}'"
  if skipSpaces bs p < bs.size then
    throw s!".tri line {lineNo}: trailing garbage after edge terms"
  return { u, v, terms := termsRev.reverse }

private def parseTriFile (path : String) : IO (Except String TriDatabase) := do
  let handle ← try
    let h ← IO.FS.Handle.mk (System.FilePath.mk path) .read
    pure (Except.ok h)
  catch e =>
    pure (Except.error s!"could not open .tri file '{path}': {e}")
  match handle with
  | .error msg => return .error msg
  | .ok h =>
    let mut entries : Array TriEntry := #[]
    let mut expectedTris : Option Nat := none
    let mut curTriId : Option Nat := none
    let mut curNumNodes : Nat := 0
    let mut curExpectedEdges : Nat := 0
    let mut curEdgesRev : List Db666.TriEdge := []
    let mut curEdgeCount : Nat := 0
    let mut lineNo : Nat := 0
    let mut parseErr : Option String := none
    while parseErr.isNone do
      let line ← h.getLine
      if line.isEmpty then
        break
      lineNo := lineNo + 1
      let bs := line.toUTF8
      let p0 := skipSpaces bs 0
      if p0 >= bs.size || bs.get! p0 == 35 then -- empty or '#'
        continue
      match readToken bs p0 with
      | .error err =>
        parseErr := some s!".tri line {lineNo}: {err}"
      | .ok none => continue
      | .ok (some (tag, p1)) =>
        if tag == "PAT_VARS" then
          match parseNatAt bs p1 with
          | some (nPatVars, p2) =>
            if nPatVars > maxSafeVar then
              parseErr := some s!".tri line {lineNo}: PAT_VARS {nPatVars} exceeds safety cap {maxSafeVar}"
            else
              let mut p := p2
              if skipSpaces bs p < bs.size then
                let mut ok := true
                for _ in [:nPatVars] do
                  match parseNatAt bs p with
                  | some (v, pNext) =>
                    if v == 0 || v > maxSafeVar then
                      parseErr := some s!".tri line {lineNo}: invalid PAT_VARS variable id {v}"
                      ok := false
                      break
                    p := pNext
                  | none =>
                    parseErr := some s!".tri line {lineNo}: invalid or truncated PAT_VARS variable list"
                    ok := false
                    break
                if ok && skipSpaces bs p < bs.size then
                  parseErr := some s!".tri line {lineNo}: trailing garbage after PAT_VARS"
          | none =>
            parseErr := some s!".tri line {lineNo}: invalid PAT_VARS count"
        else if tag == "TRIANGLES" then
          match parseNatAt bs p1 with
          | some (cnt, p2) =>
            if skipSpaces bs p2 < bs.size then
              parseErr := some s!".tri line {lineNo}: trailing garbage after TRIANGLES count"
            else
              expectedTris := some cnt
          | none => parseErr := some s!".tri line {lineNo}: invalid TRIANGLES count"
        else if tag == "TRI" then
          match curTriId with
          | some tid =>
            if curEdgeCount != curExpectedEdges then
              parseErr := some s!".tri line {lineNo}: TRI {tid} had {curEdgeCount} edges, expected {curExpectedEdges}"
              break
            entries := entries.push (buildTriEntry tid curNumNodes curEdgesRev)
          | none => pure ()
          -- TRI <tri_id> <u> <e1> <e2> <r> <num_nodes> <expected_edges>
          match parseNatAt bs p1 with
          | none => parseErr := some s!".tri line {lineNo}: missing or invalid tri_id"
          | some (tid, p2) =>
            if tid != entries.size then
              parseErr := some s!".tri line {lineNo}: non-contiguous tri_id {tid} (expected {entries.size})"
            else
              match parseNatAt bs p2 >>= fun (_, p3) =>
                    parseNatAt bs p3 >>= fun (_, p4) =>
                    parseNatAt bs p4 >>= fun (_, p5) =>
                    parseNatAt bs p5 >>= fun (_, p6) =>
                    parseNatAt bs p6 >>= fun (nn, p7) =>
                    parseNatAt bs p7 >>= fun (ee, p8) =>
                    some (nn, ee, p8) with
              | some (nn, ee, p8) =>
                if skipSpaces bs p8 < bs.size then
                  parseErr := some s!".tri line {lineNo}: trailing garbage after TRI header"
                else if nn > maxSafeVar then
                  parseErr := some s!".tri line {lineNo}: TRI num_nodes {nn} exceeds safety cap {maxSafeVar}"
                else
                  curTriId := some tid
                  curNumNodes := nn
                  curExpectedEdges := ee
                  curEdgesRev := []
                  curEdgeCount := 0
              | none =>
                parseErr := some s!".tri line {lineNo}: malformed TRI header"
        else if tag == "E" then
          if curTriId.isNone then
            parseErr := some s!".tri line {lineNo}: edge line before any TRI header"
          else
            match parseTriEdgeLine bs p1 curNumNodes lineNo with
            | .ok edge =>
              curEdgesRev := edge :: curEdgesRev
              curEdgeCount := curEdgeCount + 1
            | .error err =>
              parseErr := some err
        else
          parseErr := some s!".tri line {lineNo}: unexpected tag '{tag}'"
    match parseErr with
    | some err => return .error err
    | none =>
      match curTriId with
      | some tid =>
        if curEdgeCount != curExpectedEdges then
          return .error s!".tri EOF: TRI {tid} had {curEdgeCount} edges, expected {curExpectedEdges}"
        entries := entries.push (buildTriEntry tid curNumNodes curEdgesRev)
      | none => pure ()
      match expectedTris with
      | some cnt =>
        if entries.size != cnt then
          return .error s!".tri EOF: parsed {entries.size} triangles, header declared {cnt}"
      | none => pure ()
      match buildVarIndex entries with
      | .error err => return .error err
      | .ok varToTris => return .ok { entries, varToTris }

/-! ## 4. Untrusted Witness Discovery (Hinted Edge Match + BFS Odd-Cycle Fallback) -/

/-- Find a matching edge's `terms` between `u` and `v` in `entry` that evaluates to
    `some expectedBit` under the falsifying assignment of `clause`. -/
private def findMatchingEdgeTerms (entry : TriEntry) (clause : Db666.Clause)
    (u v : Nat) (expectedBit : Bool) : Option (List Db666.TriTerm) :=
  Id.run do
    if u >= entry.adj.size then
      return none
    for (nbr, terms) in entry.adj[u]! do
      if nbr == v then
        if Db666.evalEdgePartial clause terms == some expectedBit then
          return some terms
    return none

/-- Build `List Db666.CycleStep` from explicit `cycle_nodes` and `bits` hints. -/
private def buildStepsFromHint (entry : TriEntry) (clause : Db666.Clause)
    (nodes : Array Nat) (bits : Array Bool) : Option (List Db666.CycleStep) :=
  Id.run do
    if bits.size == 0 || nodes.size != bits.size + 1 then
      return none
    if nodes[0]! != nodes[bits.size]! then
      return none
    let mut stepsRev : List Db666.CycleStep := []
    for k in [:bits.size] do
      let u := nodes[k]!
      let v := nodes[k + 1]!
      let b := bits[k]!
      match findMatchingEdgeTerms entry clause u v b with
      | some terms =>
        stepsRev := ⟨u, v, terms, b⟩ :: stepsRev
      | none =>
        return none
    return some stepsRev.reverse

/-- Untrusted BFS 2-coloring odd-cycle finder on `entry` under the falsifying assignment
    of `clause`. Any returned cycle is subsequently certified by `Db666.verifyTCut`. -/
private def findOddCycleInTri (entry : TriEntry) (clause : Db666.Clause) :
    Option (List Db666.CycleStep) :=
  Id.run do
    let n := entry.numNodes
    let mut activeAdj : Array (Array (Nat × List Db666.TriTerm × Bool)) := Array.replicate n #[]
    for e in entry.graph do
      match Db666.evalEdgePartial clause e.terms with
      | none => pure ()
      | some bit =>
        if e.u == e.v then
          if bit then
            return some [⟨e.u, e.v, e.terms, true⟩]
        else
          activeAdj := activeAdj.modify e.u (fun arr => arr.push (e.v, e.terms, bit))
          activeAdj := activeAdj.modify e.v (fun arr => arr.push (e.u, e.terms, bit))
    let mut color : Array (Option Bool) := Array.replicate n none
    let mut parent : Array (Option (Nat × List Db666.TriTerm × Bool)) := Array.replicate n none
    let mut depth : Array Nat := Array.replicate n 0
    for root in [:n] do
      if color[root]!.isNone && activeAdj[root]!.size > 0 then
        color := color.set! root (some false)
        depth := depth.set! root 0
        let mut q : Array Nat := #[root]
        let mut qHead : Nat := 0
        while qHead < q.size do
          let u := q[qHead]!
          qHead := qHead + 1
          let cu := color[u]!.getD false
          for (v, terms, bit) in activeAdj[u]! do
            let expV := xor cu bit
            match color[v]! with
            | none =>
              color := color.set! v (some expV)
              parent := parent.set! v (some (u, terms, bit))
              depth := depth.set! v (depth[u]! + 1)
              q := q.push v
            | some cv =>
              if cv != expV then
                -- Reconstruct contiguous closed odd cycle lca -> ... -> u -> v -> ... -> lca.
                let mut a := u
                let mut b := v
                let mut upA : Array Db666.CycleStep := #[]
                let mut upB : Array Db666.CycleStep := #[]
                while depth[a]! > depth[b]! do
                  match parent[a]! with
                  | some (pa, ta, bta) =>
                    upA := upA.push ⟨pa, a, ta, bta⟩
                    a := pa
                  | none => break
                while depth[b]! > depth[a]! do
                  match parent[b]! with
                  | some (pb, tb, btb) =>
                    upB := upB.push ⟨b, pb, tb, btb⟩
                    b := pb
                  | none => break
                while a != b do
                  match parent[a]!, parent[b]! with
                  | some (pa, ta, bta), some (pb, tb, btb) =>
                    upA := upA.push ⟨pa, a, ta, bta⟩
                    upB := upB.push ⟨b, pb, tb, btb⟩
                    a := pa
                    b := pb
                  | _, _ => break
                let cycle := upA.toList.reverse ++ [⟨u, v, terms, bit⟩] ++ upB.toList
                return some cycle
    return none

/-- Untrusted search across candidate triangles for a plain DIMACS cut clause. -/
private def discoverWitnessForClause (db : TriDatabase) (clause : Db666.Clause) :
    Option Db666.TCutWitness :=
  Id.run do
    let numTris := db.entries.size
    let mut seen : Array Bool := Array.replicate numTris false
    let mut candidates : Array Nat := #[]
    for l in clause do
      if l.var < db.varToTris.size then
        for tid in db.varToTris[l.var]! do
          if tid < numTris && !seen[tid]! then
            seen := seen.set! tid true
            candidates := candidates.push tid
    for tid in candidates do
      let entry := db.entries[tid]!
      match findOddCycleInTri entry clause with
      | some steps =>
        return some ⟨tid, clause, steps⟩
      | none => pure ()
    return none

/-! ## 5. Cuts File Line Parser -/

private inductive ParsedCutLine where
  | hinted (triId : Nat) (clause : Db666.Clause) (nodes : Array Nat) (bits : Array Bool)
  | dimacs (clause : Db666.Clause)

private def patTri : ByteArray := "tri=".toUTF8
private def patClause : ByteArray := "clause=[".toUTF8
private def patNodes : ByteArray := "cycle_nodes=[".toUTF8
private def patBits : ByteArray := "bits=[".toUTF8

private def parseBracketedClause (bs : ByteArray) (pos0 : Nat) (lineNo : Nat) :
    Except String (Db666.Clause × Nat) := do
  let mut p := pos0
  let n := bs.size
  let mut litsRev : List Db666.Lit := []
  while p < n do
    p := skipSpaces bs p
    if p >= n then
      throw s!"cuts line {lineNo}: unterminated clause=[...]"
    if bs.get! p == 93 then -- ']'
      return (litsRev.reverse, p + 1)
    match parseIntBracketAt bs p with
    | some (z, p') =>
      let lit ← intToLit z
      litsRev := lit :: litsRev
      p := p'
    | none =>
      throw s!"cuts line {lineNo}: invalid literal in clause=[...]"
  throw s!"cuts line {lineNo}: unterminated clause=[...]"

private def parseBracketedNodes (bs : ByteArray) (pos0 : Nat) (lineNo : Nat) :
    Except String (Array Nat × Nat) := do
  let mut p := pos0
  let n := bs.size
  let mut nodes : Array Nat := #[]
  while p < n do
    p := skipSpaces bs p
    if p >= n then
      throw s!"cuts line {lineNo}: unterminated cycle_nodes=[...]"
    if bs.get! p == 93 then -- ']'
      return (nodes, p + 1)
    match parseNatNodeAt bs p with
    | some (node, p') =>
      nodes := nodes.push node
      p := skipSpaces bs p'
      if p < n && bs.get! p == 93 then
        return (nodes, p + 1)
      if p + 1 < n && bs.get! p == 45 && bs.get! (p + 1) == 62 then -- "->"
        p := p + 2
      else
        throw s!"cuts line {lineNo}: expected '->' or ']' in cycle_nodes=[...]"
    | none =>
      throw s!"cuts line {lineNo}: invalid node in cycle_nodes=[...]"
  throw s!"cuts line {lineNo}: unterminated cycle_nodes=[...]"

private def parseBracketedBits (bs : ByteArray) (pos0 : Nat) (lineNo : Nat) :
    Except String (Array Bool × Nat) := do
  let mut p := pos0
  let n := bs.size
  let mut bits : Array Bool := #[]
  while p < n do
    let c := bs.get! p
    if c == 93 then -- ']'
      return (bits, p + 1)
    else if c == 48 then -- '0'
      bits := bits.push false
      p := p + 1
    else if c == 49 then -- '1'
      bits := bits.push true
      p := p + 1
    else if isSpace c then
      p := p + 1
    else
      throw s!"cuts line {lineNo}: invalid bit character in bits=[...]"
  throw s!"cuts line {lineNo}: unterminated bits=[...]"

private def parseDimacsClauseLine (bs : ByteArray) (pos0 : Nat) (lineNo : Nat) :
    Except String Db666.Clause := do
  let mut p := pos0
  let n := bs.size
  let mut litsRev : List Db666.Lit := []
  let mut sawZero := false
  while p < n do
    p := skipSpaces bs p
    if p >= n then
      break
    match parseIntAt bs p with
    | some (0, p') =>
      if skipSpaces bs p' < n then
        throw s!"cuts line {lineNo}: trailing garbage after terminating 0 in DIMACS cut clause"
      sawZero := true
      break
    | some (z, p') =>
      let lit ← intToLit z
      litsRev := lit :: litsRev
      p := p'
    | none =>
      throw s!"cuts line {lineNo}: invalid integer in DIMACS cut clause"
  if !sawZero then
    throw s!"cuts line {lineNo}: missing terminating 0 in DIMACS cut clause"
  return litsRev.reverse

private def parseCutLine (bs : ByteArray) (pos0 : Nat) (lineNo : Nat) :
    Except String ParsedCutLine := do
  let firstTok ← match readToken bs pos0 with
    | .ok r => .ok r
    | .error err => .error s!"cuts line {lineNo}: {err}"
  match firstTok with
  | some ("CUT", pAfterCut) =>
    let pTriStart := skipSpaces bs pAfterCut
    if !startsWithAt bs pTriStart patTri then
      throw s!"cuts line {lineNo}: expected 'tri=<id>' immediately after CUT"
    let (triId, p1) ← match parseNatAt bs (pTriStart + patTri.size) with
      | some r => .ok r
      | none => .error s!"cuts line {lineNo}: invalid tri=<id>"
    let pCl ← match findAfter bs patClause p1 with
      | some p => .ok p
      | none => .error s!"cuts line {lineNo}: missing clause=[...]"
    let (clause, p2) ← parseBracketedClause bs pCl lineNo
    let p3 := skipSpaces bs p2
    if p3 >= bs.size then
      return .hinted triId clause #[] #[]
    else if startsWithAt bs p3 patNodes then
      let (nodes, p4) ← parseBracketedNodes bs (p3 + patNodes.size) lineNo
      let p5 := skipSpaces bs p4
      if !startsWithAt bs p5 patBits then
        throw s!"cuts line {lineNo}: cycle_nodes=[...] must be followed by bits=[...]"
      let (bits, p6) ← parseBracketedBits bs (p5 + patBits.size) lineNo
      if skipSpaces bs p6 < bs.size then
        throw s!"cuts line {lineNo}: trailing garbage after bits=[...]"
      return .hinted triId clause nodes bits
    else if startsWithAt bs p3 patBits then
      let (bits, p4) ← parseBracketedBits bs (p3 + patBits.size) lineNo
      let p5 := skipSpaces bs p4
      if !startsWithAt bs p5 patNodes then
        throw s!"cuts line {lineNo}: bits=[...] must be followed by cycle_nodes=[...]"
      let (nodes, p6) ← parseBracketedNodes bs (p5 + patNodes.size) lineNo
      if skipSpaces bs p6 < bs.size then
        throw s!"cuts line {lineNo}: trailing garbage after cycle_nodes=[...]"
      return .hinted triId clause nodes bits
    else
      throw s!"cuts line {lineNo}: unexpected trailing tokens after clause=[...]"
  | _ =>
    let clause ← parseDimacsClauseLine bs pos0 lineNo
    return .dimacs clause

/-! ## 6. Certification Driver & CLI Argument Parsing -/

private structure CliConfig where
  triPath : String
  cutsPath : String
  maxCuts : Option Nat := none
  progress : Nat := 10000

private def parseArgs (args : List String) : Except String CliConfig := do
  let mut triPath : Option String := none
  let mut cutsPath : Option String := none
  let mut maxCuts : Option Nat := none
  let mut progress : Option Nat := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--tri" :: p :: tl =>
      if triPath.isSome then
        throw "duplicate --tri flag"
      if p.isEmpty || p.startsWith "-" then
        throw s!"invalid --tri path '{p}' (flag value cannot be empty or start with '-')"
      triPath := some p
      rest := tl
    | "--cuts" :: p :: tl =>
      if cutsPath.isSome then
        throw "duplicate --cuts flag"
      if p.isEmpty || p.startsWith "-" then
        throw s!"invalid --cuts path '{p}' (flag value cannot be empty or start with '-')"
      cutsPath := some p
      rest := tl
    | "--max-cuts" :: s :: tl =>
      if maxCuts.isSome then
        throw "duplicate --max-cuts flag"
      match s.toNat? with
      | some 0 =>
        throw "invalid --max-cuts value '0' (must be at least 1)"
      | some n =>
        maxCuts := some n
        rest := tl
      | none => throw s!"invalid --max-cuts value '{s}' (expected positive integer)"
    | "--progress" :: s :: tl =>
      if progress.isSome then
        throw "duplicate --progress flag"
      match s.toNat? with
      | some n =>
        progress := some n
        rest := tl
      | none => throw s!"invalid --progress value '{s}' (expected non-negative integer)"
    | flag :: _ =>
      throw s!"unknown or incomplete argument '{flag}'"
    | [] => break
  let tp ← match triPath with
    | some p => .ok p
    | none => .error "missing required flag --tri <path>"
  let cp ← match cutsPath with
    | some p => .ok p
    | none => .error "missing required flag --cuts <path>"
  return { triPath := tp, cutsPath := cp, maxCuts, progress := progress.getD 10000 }

private def printUsage : IO Unit := do
  IO.eprintln "Usage:"
  IO.eprintln "  tcut_check_fast --tri <path> --cuts <path> [--max-cuts <N>] [--progress <N>]"

/-- Build an untrusted witness for one parsed cut line, then certify it strictly
    through the kernel-verified `Db666.verifyTCut` checker. -/
private def certifyOneCut (db : TriDatabase) (parsed : ParsedCutLine) :
    Except String Unit :=
  match parsed with
  | .hinted triId clause nodes bits =>
    if h : triId < db.entries.size then
      let entry := db.entries[triId]
      let stepsOpt :=
        match buildStepsFromHint entry clause nodes bits with
        | some steps => some steps
        | none => findOddCycleInTri entry clause
      match stepsOpt with
      | none =>
        .error s!"no odd-parity cycle witness found in tri {triId}"
      | some steps =>
        if Db666.verifyTCut entry.graph clause steps then
          .ok ()
        else
          .error s!"kernel-verified Db666.verifyTCut rejected witness for tri {triId}"
    else
      .error s!"tri_id {triId} out of range (loaded {db.entries.size} triangles)"
  | .dimacs clause =>
    match discoverWitnessForClause db clause with
    | none =>
      .error "no triangle with an odd-parity cycle witness found for DIMACS cut clause"
    | some w =>
      if h : w.triId < db.entries.size then
        let entry := db.entries[w.triId]
        if Db666.verifyTCut entry.graph w.clause w.cycleEdges then
          .ok ()
        else
          .error s!"kernel-verified Db666.verifyTCut rejected discovered witness for tri {w.triId}"
      else
        .error s!"discovered tri_id {w.triId} out of range"

private def runCli (cfg : CliConfig) : IO UInt32 := do
  match cfg.maxCuts with
  | some 0 =>
    IO.eprintln "FAILED: invalid --max-cuts value '0' (must be at least 1)"
    return 1
  | _ => pure ()
  let db ← match ← parseTriFile cfg.triPath with
    | .ok d => pure d
    | .error err =>
      IO.eprintln s!"FAILED: {err}"
      return 1
  let h ← try
    let handle ← IO.FS.Handle.mk (System.FilePath.mk cfg.cutsPath) .read
    pure (Except.ok handle)
  catch e =>
    pure (Except.error s!"could not open cuts file '{cfg.cutsPath}': {e}")
  match h with
  | .error msg =>
    IO.eprintln s!"FAILED: {msg}"
    return 1
  | .ok handle =>
    let mut lineNo : Nat := 0
    let mut cutIdx : Nat := 0
    let mut verified : Nat := 0
    let mut stoppedEarly : Bool := false
    while true do
      let line ← handle.getLine
      if line.isEmpty then
        break
      lineNo := lineNo + 1
      let bs := line.toUTF8
      let p0 := skipSpaces bs 0
      if p0 >= bs.size || bs.get! p0 == 35 then -- empty or '#'
        continue
      match cfg.maxCuts with
      | some lim =>
        if cutIdx >= lim then
          stoppedEarly := true
          break
      | none => pure ()
      cutIdx := cutIdx + 1
      match parseCutLine bs p0 lineNo with
      | .error err =>
        IO.eprintln s!"FAILED at cut #{cutIdx} (line {lineNo}): {err}"
        return 1
      | .ok parsed =>
        match certifyOneCut db parsed with
        | .error err =>
          IO.eprintln s!"FAILED at cut #{cutIdx} (line {lineNo}): {err}"
          return 1
        | .ok () =>
          verified := verified + 1
          if cfg.progress > 0 && verified % cfg.progress == 0 then
            IO.println s!"PROGRESS: {verified} (T)-cuts certified..."
            (← IO.getStdout).flush
    if cutIdx == 0 then
      IO.eprintln "ERROR: no (T)-cuts found in cuts file"
      return 1
    if stoppedEarly then
      IO.println s!"PARTIAL_VERIFIED: {verified} (T)-cuts certified (--max-cuts limit reached)"
    else
      IO.println s!"VERIFIED: {verified}/{cutIdx} (T)-cuts certified by Lean 4 kernel-verified TCutVerifyFast"
    return 0

end Db666.TCutCliFast

/-- Standalone native CLI entry point:
    `tcut_check_fast --tri <path> --cuts <path> [--max-cuts <N>] [--progress <N>]` -/
def main (args : List String) : IO UInt32 := do
  if args.contains "--help" || args.contains "-h" then
    Db666.TCutCliFast.printUsage
    return 0
  match Db666.TCutCliFast.parseArgs args with
  | .error err =>
    IO.eprintln s!"FAILED: {err}"
    Db666.TCutCliFast.printUsage
    return 1
  | .ok cfg =>
    Db666.TCutCliFast.runCli cfg
