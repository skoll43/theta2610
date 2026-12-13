import Db666Verify.LratVerifyFast
import Db666Verify.LratCli

namespace Theta2610ParserRegressionV3

private def fastClauseCount (text : String) : Option Nat :=
  match Db666.parseDimacsCnfFast text.toUTF8 with
  | .ok (_, _, count) => some count
  | .error _ => none

private def slowClauseCount (text : String) : Option Nat :=
  match Db666.parseDimacsCnf text with
  | .ok db => some db.length
  | .error _ => none

-- All 15 audited cases: fast and slow MUST agree identically under the unified strict grammar.
private def parserCases : List (String × String × Option Nat) := [
  ("valid", "p cnf 1 1\n1 0\n", some 1),
  ("integer_at_EOF", "p cnf 1 1\n1 0", some 1),
  ("missing_header", "1 0\n", none),
  ("header_count_mismatch", "p cnf 1 2\n1 0\n", none),
  ("variable_exceeds_header", "p cnf 1 1\n2 0\n", none),
  ("negative_zero", "p cnf 1 1\n1 -0\n", none),
  ("negative_double_zero", "p cnf 1 1\n1 -00\n", none),
  ("glued_integer", "p cnf 1 1\n1-1 0\n", none),
  ("missing_space_after_p", "pcnf 1 1\n1 0\n", none),
  ("header_after_clause", "1 0\np cnf 1 1\n", none),
  ("satlib_percent_zero_suffix", "p cnf 1 1\n1 0\n%\n0\n", some 1),
  ("percent_arbitrary_suffix", "p cnf 1 1\n1 0\n%garbage\n-1 0\n", some 1),
  ("percent_inline", "p cnf 1 1\n1 0 %garbage\n", none),
  ("comment_inside_clause", "p cnf 1 1\n1 c arbitrary\n0\n", none),
  ("duplicate_header", "p cnf 1 1\np cnf 1 1\n1 0\n", none)
]

def run : IO Unit := do
  for (name, input, expected) in parserCases do
    let fast := fastClauseCount input
    let slow := slowClauseCount input
    IO.println s!"{name}: fast={reprStr fast}; slow={reprStr slow}"
    unless fast == expected && slow == expected do
      throw <| IO.userError s!"FAIL {name}: got fast={reprStr fast}, slow={reprStr slow}, expected={reprStr expected}"
  IO.println s!"PASS: All {parserCases.length}/{parserCases.length} strict unified parser cases matched identically."

#eval run

end Theta2610ParserRegressionV3
