import Db666Verify.LratVerify
import Db666Verify.LratVerifyFast

/-!
# LratCli: Standalone Verified Lean 4 LRAT File Parser & CLI Checker

Provides pure, total DIMACS CNF and LRAT proof parsers wired directly to
`Db666.checkLratProof` and `Db666.checkLratProof_sound` (`0 sorry`, `0` custom axioms,
`0 native_decide`), together with a runnable `main` entry point:

```
lake env lean --run Db666Verify/LratCli.lean <cnf_path> <lrat_path>
```
-/

namespace Db666

/-! ## 1. Pure, Total Tokenization & Literal Helpers -/

/-- Split a line into non-empty whitespace-separated tokens (total, structural). -/
private def tokenizeChars : List Char → List Char → List String → List String
  | [], cur, acc =>
    if cur.isEmpty then acc.reverse
    else (String.ofList cur.reverse :: acc).reverse
  | c :: cs, cur, acc =>
    if c == ' ' || c == '\t' || c == '\r' || c == '\n' then
      if cur.isEmpty then tokenizeChars cs [] acc
      else tokenizeChars cs [] (String.ofList cur.reverse :: acc)
    else
      tokenizeChars cs (c :: cur) acc

/-- Split a single line into non-empty whitespace-separated tokens. -/
def tokenizeLine (line : String) : List String :=
  tokenizeChars line.toList [] []

/-- Convert a non-zero signed DIMACS integer into a `Lit`. -/
def intToLit (n : Int) : Except String Lit :=
  if n > 0 then .ok ⟨n.toNat, true⟩
  else if n < 0 then .ok ⟨(-n).toNat, false⟩
  else .error "DIMACS literal cannot be 0"

/-- Return `true` if a token starts with character `ch`. -/
private def startsWithChar (s : String) (ch : Char) : Bool :=
  match s.toList with
  | c :: _ => c == ch
  | [] => false

/-! ## 2. Pure, Total DIMACS CNF Parser (Unified with `parseDimacsCnfFast`) -/

/-- Convert a 1-based `FastClauseDB` (`db[0] = none`, `db[1..m]`) into a list-based `ClauseDB`. -/
private def fastDbToClauseDB (db : FastClauseDB) : ClauseDB :=
  let rec go (i : Nat) (accRev : ClauseDB) : ClauseDB :=
    if h : i < db.size then
      match db[i] with
      | some c => go (i + 1) ((i, c) :: accRev)
      | none => go (i + 1) accRev
    else
      accRev.reverse
  termination_by db.size - i
  go 1 []

/--
Pure, total DIMACS CNF parser sharing the exact strict grammar of `parseDimacsCnfFast`:
requires `p cnf <V> <C>` at line start before any clause, enforces exact clause count and
variable bound, rejects `-0`/`-00` and glued integers, and treats line-initial `%` as SATLIB EOF.
-/
def parseDimacsCnf (content : String) : Except String ClauseDB :=
  match parseDimacsCnfFast content.toUTF8 with
  | .error e => .error e
  | .ok (db, _, _) => .ok (fastDbToClauseDB db)

/-! ## 3. Pure, Total LRAT Proof Parser -/

/-- Split a token list at the first `"0"` token. -/
private def splitAtZero : List String → List String → Option (List String × List String)
  | [], _ => none
  | tok :: rest, accRev =>
    if tok == "0" then some (accRev.reverse, rest)
    else splitAtZero rest (tok :: accRev)

/-- Parse a list of tokens as positive clause IDs (`Nat`). -/
private def parseNatList (lineNum : Nat) : List String → List Nat → Except String (List Nat)
  | [], accRev => .ok accRev.reverse
  | tok :: rest, accRev =>
    match tok.toNat? with
    | some n =>
      if n > 0 then parseNatList lineNum rest (n :: accRev)
      else .error s!"Line {lineNum}: expected positive clause ID, got '{tok}'"
    | none => .error s!"Line {lineNum}: invalid clause ID '{tok}'"

/-- Parse a list of tokens as non-zero signed literals into a `Clause`. -/
private def parseLitList (lineNum : Nat) : List String → List Lit → Except String Clause
  | [], accRev => .ok accRev.reverse
  | tok :: rest, accRev =>
    match tok.toInt? with
    | some n =>
      match intToLit n with
      | .ok lit => parseLitList lineNum rest (lit :: accRev)
      | .error e => .error s!"Line {lineNum}: {e}"
    | none => .error s!"Line {lineNum}: invalid literal '{tok}'"

/-- Parse a list of tokens as non-zero signed LRAT hint integers. -/
private def parseHintInts (lineNum : Nat) : List String → List Int → Except String (List Int)
  | [], accRev => .ok accRev.reverse
  | tok :: rest, accRev =>
    match tok.toInt? with
    | some n =>
      if n == 0 then .error s!"Line {lineNum}: unexpected 0 inside hint list"
      else parseHintInts lineNum rest (n :: accRev)
    | none => .error s!"Line {lineNum}: invalid hint integer '{tok}'"

/--
Group RAT hints starting from the first negative clause ID:
each negative `-cid` opens a new `(cid, subHints)` pair populated by subsequent
positive hints until the next negative ID.
-/
private def groupRatHints :
    List Int → Nat → List Nat → List (Nat × List Nat) → List (Nat × List Nat)
  | [], curCid, curSubRev, pairsRev =>
    ((curCid, curSubRev.reverse) :: pairsRev).reverse
  | h :: rest, curCid, curSubRev, pairsRev =>
    if h < 0 then
      groupRatHints rest (-h).toNat [] ((curCid, curSubRev.reverse) :: pairsRev)
    else
      groupRatHints rest curCid (h.toNat :: curSubRev) pairsRev

/-- Split signed LRAT hints into leading positive `rupHints` and `ratHints` pairs. -/
private def splitRatHints : List Int → List Nat → (List Nat × List (Nat × List Nat))
  | [], rupRev => (rupRev.reverse, [])
  | h :: rest, rupRev =>
    if h < 0 then
      (rupRev.reverse, groupRatHints rest (-h).toNat [] [])
    else
      splitRatHints rest (h.toNat :: rupRev)

/-- Parse a single non-empty, non-comment LRAT line. -/
private def parseLratLine (lineNum : Nat) (toks : List String) : Except String LratStep :=
  match toks with
  | [] => .error s!"Line {lineNum}: empty LRAT step"
  | idTok :: "d" :: rest =>
    match idTok.toNat? with
    | none => .error s!"Line {lineNum}: invalid step ID '{idTok}'"
    | some _ =>
      match splitAtZero rest [] with
      | none => .error s!"Line {lineNum}: deletion step missing terminating 0"
      | some (delToks, trailing) =>
        if !trailing.isEmpty then
          .error s!"Line {lineNum}: unexpected trailing tokens after deletion 0"
        else
          match parseNatList lineNum delToks [] with
          | .error e => .error e
          | .ok delIds => .ok (LratStep.delete delIds)
  | idTok :: rest =>
    match idTok.toNat? with
    | none => .error s!"Line {lineNum}: invalid clause ID '{idTok}'"
    | some id =>
      if id == 0 then
        .error s!"Line {lineNum}: clause ID must be positive"
      else
        match splitAtZero rest [] with
        | none => .error s!"Line {lineNum}: addition step {id} missing clause terminator 0"
        | some (litToks, afterClause) =>
          match splitAtZero afterClause [] with
          | none => .error s!"Line {lineNum}: addition step {id} missing hint terminator 0"
          | some (hintToks, trailing) =>
            if !trailing.isEmpty then
              .error s!"Line {lineNum}: unexpected trailing tokens after hints in step {id}"
            else
              match parseLitList lineNum litToks [] with
              | .error e => .error e
              | .ok clause =>
                match parseHintInts lineNum hintToks [] with
                | .error e => .error e
                | .ok hintInts =>
                  if hintInts.any (fun h => h < 0) then
                    match clause with
                    | [] =>
                      .error s!"Line {lineNum}: RAT step {id} has empty clause (no pivot)"
                    | pivot :: _ =>
                      let (rupHints, ratHints) := splitRatHints hintInts []
                      .ok (LratStep.addRat id pivot clause rupHints ratHints)
                  else
                    .ok (LratStep.addRup id clause (hintInts.map Int.toNat))

/-- Parse all lines of an LRAT proof file into `List LratStep`. -/
private def parseLratLines :
    Nat → List String → List LratStep → Except String (List LratStep)
  | _, [], accRev => .ok accRev.reverse
  | lineNum, line :: rest, accRev =>
    match tokenizeLine line with
    | [] => parseLratLines (lineNum + 1) rest accRev
    | first :: _ =>
      if startsWithChar first 'c' then
        parseLratLines (lineNum + 1) rest accRev
      else
        match parseLratLine lineNum (tokenizeLine line) with
        | .error e => .error e
        | .ok step => parseLratLines (lineNum + 1) rest (step :: accRev)

/--
Pure, total LRAT proof parser.
Skips `c` comment lines and blank lines, handling:
- deletion lines `<id> d <del1> <del2> ... 0` → `LratStep.delete [...]`
- RUP addition lines `<id> <lits...> 0 <pos_hints...> 0` → `LratStep.addRup`
- RAT addition lines `<id> <lits...> 0 <rup_hints...> -<cid> <sub_hints...> ... 0` → `LratStep.addRat`
-/
def parseLrat (content : String) : Except String (List LratStep) :=
  parseLratLines 1 (content.splitOn "\n") []

/-! ## 4. Verified CLI Soundness Theorem -/

/--
**Verified CLI Soundness Theorem (`verifyLratFiles_sound`):**
If `parseDimacsCnf cnfStr = .ok db`, `parseLrat lratStr = .ok steps`, and
`checkLratProof db steps = true`, then the parsed clause database `db` is
mathematically unsatisfiable (`∀ a : Assign, dbEval a db = false`).
-/
theorem verifyLratFiles_sound (cnfStr lratStr : String) (db : ClauseDB) (steps : List LratStep)
    (_hCnf : parseDimacsCnf cnfStr = .ok db)
    (_hLrat : parseLrat lratStr = .ok steps)
    (hCheck : checkLratProof db steps = true) :
    ∀ a : Assign, dbEval a db = false :=
  Db666.checkLratProof_sound db steps hCheck

end Db666

/-! ## 5. Standalone CLI Entry Point -/

/-- CLI entry point: `lake env lean --run Db666Verify/LratCli.lean <cnf_path> <lrat_path>`. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [cnfPath, lratPath] =>
    let cnfStr ←
      try IO.FS.readFile (System.FilePath.mk cnfPath)
      catch e =>
        IO.eprintln s!"FAILED: could not read CNF file '{cnfPath}': {e}"
        return 1
    let lratStr ←
      try IO.FS.readFile (System.FilePath.mk lratPath)
      catch e =>
        IO.eprintln s!"FAILED: could not read LRAT file '{lratPath}': {e}"
        return 1
    match Db666.parseDimacsCnf cnfStr with
    | .error err =>
      IO.eprintln s!"FAILED: CNF parse error: {err}"
      return 1
    | .ok db =>
      match Db666.parseLrat lratStr with
      | .error err =>
        IO.eprintln s!"FAILED: LRAT parse error: {err}"
        return 1
      | .ok steps =>
        if Db666.checkLratProof db steps then
          IO.println s!"VERIFIED UNSAT: {db.length} clauses, {steps.length} LRAT steps"
          return 0
        else
          IO.eprintln s!"FAILED: LRAT proof verification rejected ({db.length} clauses, {steps.length} LRAT steps)"
          return 1
  | _ =>
    IO.eprintln "Usage: lake env lean --run Db666Verify/LratCli.lean <cnf_path> <lrat_path>"
    return 1
