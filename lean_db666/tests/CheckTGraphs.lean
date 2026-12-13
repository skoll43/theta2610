import TGraphs

/-!
Emit the triangle parity metadata directly from the Lean graphs. The reference
is used only for byte comparison. No cut witnesses or LRAT proofs are needed.
-/

open Db666 Db666.ThetaT

private def signed (l : Lit) : String :=
  (if l.pol then "" else "-") ++ toString l.var

private def renderTerm : TriTerm → String
  | .lit a => s!" L {signed a}"
  | .xor2 a b => s!" X {signed a} {signed b}"
  | .and2 a b => s!" A {signed a} {signed b}"
  | .xorAnd a b o => s!" XA {signed a} {signed b} {signed o}"

private def renderEdge (e : TriEdge) : String :=
  s!"E {e.u} {e.v} {e.terms.length}" ++ String.join (e.terms.map renderTerm) ++ "\n"

private def renderBlock (i : Nat) (t : Shape) (g : TriGraph) : ByteArray :=
  (s!"TRI {i} {t.u.val} {t.a.val} {t.b.val} {t.r.val} {t.nodes.length} {g.length}\n" ++
    String.join (g.map renderEdge)).toUTF8

private def header : ByteArray :=
  let ids := String.intercalate " " ((List.range' 1 1938).map toString)
  ("# theta2610_cegar triangle parity metadata v1\n" ++
    s!"PAT_VARS 1938 {ids}\nTRIANGLES {shapes.length}\n").toUTF8

private def compareBytes (original generated : ByteArray) : IO Unit := do
  if original == generated then return
  let mut line := 1
  for i in [:min original.size generated.size] do
    if original[i]! != generated[i]! then
      throw (IO.userError s!"Mismatch at line {line}, byte {i}: archive {original[i]!}, Lean {generated[i]!}")
    if original[i]! == 10 then line := line + 1
  throw (IO.userError s!"Length mismatch, archive {original.size}, Lean {generated.size}")

/-- Mutate the first graph before rendering it. The rest of the generated file
is reused so that no change to an unrelated edge can account for rejection. -/
private def negatives (original body : ByteArray) : IO Unit := do
  let t :: _ := shapes | throw (IO.userError "Missing first shape")
  let (x :: y :: xs) :: _ := graphs | throw (IO.userError "Missing first two equations")
  let [.lit a, .xor2 b c] := x.terms | throw (IO.userError "Expected L and X at the head")
  let [.and2 d e, .xorAnd f g h] := y.terms | throw (IO.userError "Expected A and XA at the crossing")
  let reject := fun (label : String) (i : Nat) (block : TriGraph) => do
    if original == header ++ renderBlock i t block ++ body then
      throw (IO.userError s!"Accepted {label}")
  let block := x :: y :: xs
  reject "wrong triangle index" 1 block
  reject "wrong endpoint" 0 ({x with v := y.v} :: y :: xs)
  reject "reordered equations" 0 (y :: x :: xs)
  reject "omitted equation" 0 (y :: xs)
  reject "reversed spoke" 0 ({x with terms := [.lit a.neg, .xor2 b c]} :: y :: xs)
  reject "flipped base comparison" 0 ({x with terms := [.lit a, .xor2 b c.neg]} :: y :: xs)
  reject "wrong A guard" 0 (x :: {y with terms := [.and2 d e.neg, .xorAnd f g h]} :: xs)
  reject "wrong XA guard" 0 (x :: {y with terms := [.and2 d e, .xorAnd f g h.neg]} :: xs)
  IO.println "Rejected 8 mutations of indices, endpoints, equation order, omission and L/X/A/XA polarities."

def main (args : List String) : IO Unit := do
  let [input, output] := args | throw (IO.userError "Expected original.tri output.tri")
  if input == output then throw (IO.userError "Use a distinct output path")
  unless graphs.length == 282 && shapes.length == graphs.length do
    throw (IO.userError "Unexpected number of parity graphs")
  let mut nodes := 0
  let mut equations := 0
  let mut empty := 0
  let mut terms := 0
  let mut blocks := ByteArray.empty
  let mut firstSize := 0
  for i in [:graphs.length], t in shapes, g in graphs do
    let n := t.nodes.length
    nodes := nodes + n
    equations := equations + g.length
    for e in g do
      unless e.u < n && e.v < n && e.u != e.v do
        throw (IO.userError s!"Invalid endpoints in triangle {i}")
      if e.terms.isEmpty then empty := empty + 1
      terms := terms + e.terms.length
    let block := renderBlock i t g
    if i == 0 then firstSize := block.size
    blocks := blocks ++ block
  let generated := header ++ blocks
  let original ← IO.FS.readBinFile input
  compareBytes original generated
  unless nodes == 29963 && equations == 55015 && empty == 87 && terms == 145316 &&
      generated.size == 2493838 do
    throw (IO.userError "Unexpected dimensions")
  IO.println s!"Exact match of {generated.size} bytes across {graphs.length} graphs and {nodes} nodes."
  IO.println s!"Checked {equations} equations, {empty} empty right sides, {terms} parity terms."
  negatives original (blocks.extract firstSize blocks.size)
  IO.FS.writeBinFile output generated
  IO.println s!"Wrote {output}."
