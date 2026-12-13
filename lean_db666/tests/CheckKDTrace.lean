import Db666Verify.Theta2610KD

/-!
Run with `lake env lean --run tests/CheckKDTrace.lean operations.txt original.cnf`.
The Python replay authenticates the archived CNF. Here the trace contains only
operands, offsets and lengths. Lean reconstructs the clauses and allocated IDs.
This execution checks syntax and freshness, independently of the hypotheses
about drawings in `KDTrace.laws`.
-/

open Db666 Db666.KDTrace Db666.KSignedSum

private def nat (s : String) : Except String Nat := do
  let some n := s.toNat? | throw s!"invalid natural number {s}"
  return n

private def literal (s : String) : Except String Lit := do
  let some n := s.toInt? | throw s!"invalid literal {s}"
  if n == 0 then throw "zero is not a literal"
  return ⟨n.natAbs, n > 0⟩

private def bit : String → Except String Bit
  | "T" => pure (.const true)
  | "F" => pure (.const false)
  | s => .lit <$> literal s

private def signal (s : String) : Except String KPortOrder.Signal := do
  match ← bit s with
  | .const b => return .inl b
  | .lit l => return .inr l

private def terms : List String → Except String (List Term)
  | [] => pure []
  | act :: pos :: rest => do
    let active ← if act == "T" then pure none else some <$> literal act
    return ⟨active, ← literal pos⟩ :: (← terms rest)
  | [_] => throw "incomplete term"

private def parseStep (kind : String) (args : List String) : Except String Step := do
  match kind, args with
  | "and", [x, y] => return .gate .andGate (← literal x) (← literal y)
  | "xor", [x, y] => return .gate .xorGate (← literal x) (← literal y)
  | "prec", [x, y, o] => return .prec (← literal x) (← literal y) (← literal o)
  | "e1", [x, q, o] => return .interval .e1 (← literal x) (← literal q) (← literal o)
  | "e2", [q, x, o] => return .interval .e2 (← literal x) (← literal q) (← literal o)
  | "K1", [x, y, z] => return .star (← signal x) (← signal y) (← signal z)
  | "sum", x :: y :: rest => return .balance (← terms rest) (← bit x) (← bit y)
  | _, _ => throw s!"malformed operation {kind}"

private def render (c : Clause) : String :=
  String.intercalate " " ((c.map fun l =>
    (if l.pol then "" else "-") ++ toString l.var) ++ ["0"])

private def check (line : String) (dimacs : Array String) (first offset : Nat) :
    Except String (Nat × Nat) := do
  let kind :: varId :: start :: count :: args := line.splitOn " "
    | throw "incomplete trace line"
  unless (← nat varId) == first && (← nat start) == offset do
    throw s!"expected ID {first} and offset {offset}"
  let step ← parseStep kind args
  unless step.valid first do throw s!"invalid allocation for {line}"
  let cs := step.clauses first
  unless cs.length == (← nat count) do throw s!"wrong clause count for {line}"
  for c in cs, i in [offset:offset + cs.length] do
    let some expected := dimacs[i + 1]? | throw "short DIMACS file"
    unless render c == expected do
      throw s!"clause {i}: expected {expected}, obtained {render c}"
  return (step.after first, offset + cs.length)

def main (args : List String) : IO Unit := do
  let [tracePath, dimacsPath] := args | throw (IO.userError "expected trace and CNF paths")
  let lines ← IO.FS.lines tracePath
  let dimacs ← IO.FS.lines dimacsPath
  unless dimacs[0]? == some "p cnf 103139 484781" && dimacs.size == 484782 do
    throw (IO.userError "unexpected Θ(2,6,10) DIMACS header or length")
  let order := Theta2610Encoder.orderCNF
  unless order.length == 15288 && bounded 1939 order do
    throw (IO.userError "unexpected order prefix")
  for c in order, i in [1:order.length + 1] do
    unless dimacs[i]? == some (render c) do
      throw (IO.userError s!"order clause mismatch on DIMACS line {i + 1}")
  let mut cursor := (1939, order.length)
  for line in lines, i in [1:lines.size + 1] do
    match check line dimacs cursor.1 cursor.2 with
    | .error reason => throw (IO.userError s!"trace line {i}: {reason}")
    | .ok nextCursor => cursor := nextCursor
  unless cursor == (63593, 324141) && lines.size == 44184 do
    throw (IO.userError s!"incomplete K/D2 trace ending at {cursor}")
  IO.println s!"Matched {order.length} order clauses, {lines.size} K/D2 operations, {cursor.2 - order.length} K/D2 clauses, {cursor.1 - 1939} fresh IDs. Total prefix: {cursor.2} clauses."
