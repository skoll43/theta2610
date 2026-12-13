import LDirect
import LShort
import LPair
import LPack

/-! Regression checks independent of the large DIMACS file. -/

namespace Db666.CheckLBatch

open ThetaT ThetaT.LBatch

private def tiny : ClauseDB := [(1,[posLit 1,posLit 2]),(2,[negLit 1,posLit 2]),
    (3,[posLit 1,negLit 2]),(4,[negLit 1,negLit 2])]

private def up : LratStep := .addRup 5 [posLit 2] [1,2]
private def finish : LratStep := .addRup 6 [] [5,3,4]

theorem two_steps : LRup.check tiny [up,finish] = true ∧
    checkLratProof tiny [up,finish] = true := by decide +kernel

theorem missing : LRup.check tiny [finish] = false ∧ LRup.check tiny [up] = false ∧
    LRup.check tiny [] = false := by decide +kernel

theorem polarity : LRup.check tiny [.addRup 5 [negLit 2] [1,2],finish] = false := by
  decide +kernel

theorem stale : LRup.check tiny [up,.addRup 6 [] [5,3,42]] = false := by decide +kernel

theorem unsupported : LRup.check tiny [.delete [1],up,finish] = false ∧
    LRup.check tiny [.addRat 5 (posLit 2) [] [] [],finish] = false := by decide +kernel

theorem large_id : LRup.check [(1,[posLit 103139]),(2,[negLit 103139])]
    [.addRup 3 [] [1,2]] = true ∧
    LRup.check [(1,[posLit 103138]),(2,[negLit 103139])]
    [.addRup 3 [] [1,2]] = false := by decide +kernel

theorem cube_mismatch : covered [leaf230] leaf230.item = true ∧
    covered [leaf230] (216,leaf230.item.2) = false ∧
    covered [leaf230] (230,leaf216.item.2) = false ∧
    covered [leaf230] (230,leaf230.item.2.reverse) = false := by decide +kernel

theorem wrong_db : leaf230.present #[none] = false := by decide +kernel

theorem direct_examples : blocked (0, [negLit 19,negLit 87]) = true ∧
    blocked (159, [posLit 15,negLit 20]) = true ∧ blocked (0,[]) = false := by decide +kernel

theorem archive_steps : leaf230.steps.length = 2 ∧ leaf225.steps.length = 2 ∧
    leaf216.steps.length = 2 ∧ leaf17.steps.length = 1 ∧ leaf227.steps.length = 1 := by
  decide +kernel

#print axioms two_steps
#print axioms missing
#print axioms polarity
#print axioms stale
#print axioms unsupported
#print axioms large_id
#print axioms cube_mismatch
#print axioms wrong_db
#print axioms direct_examples
#print axioms archive_steps

end Db666.CheckLBatch
