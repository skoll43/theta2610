import QSegment

/-! Check dependency ordering, signed rows and segment boundaries. -/
namespace Db666.ThetaT.LBatch.Q.Tests

def db : ClauseDB :=
  [(1,[posLit 1, posLit 2]),(2,[negLit 1]),(3,[negLit 2])]

def first : Segment :=
  ⟨db.take 2,[.addRup 4 [posLit 2] [1,2]]⟩

def last : Segment :=
  ⟨[(4,[posLit 2]),(3,[negLit 2])],[.addRup 5 [] [4,3]]⟩

example : first.Checked db := ⟨by decide +kernel,by decide +kernel⟩
example : last.Checked (first.next db) := ⟨by decide +kernel,by decide +kernel⟩
example : last.needs.isSublist db = false := by decide +kernel
example : [(4,[negLit 2])].isSublist (first.next db) = false := by decide +kernel
example : [(4,[posLit 2]),(4,[posLit 2])].isSublist (first.next db) = false := by decide +kernel
example : LRup.segment db [.addRup 4 [] [1,2]] = false := by decide +kernel
example : LRup.segment db [.addRup 4 [negLit 2] [1,2]] = false := by decide +kernel
example : LRup.segment db [.addRup 4 [posLit 2] [1,4]] = false := by decide +kernel
example : LRup.segment db [.addRup 4 [posLit 2] [1,2],.delete [4]] = false := by decide +kernel
example : (LRup.outputs first.steps).any (fun r => r.2.isEmpty) = false := by decide +kernel

example (a : Assign) (sat : dbEval a db = true) : False := by
  have h : first.Checked db := ⟨by decide +kernel,by decide +kernel⟩
  have l : last.Checked (first.next db) := ⟨by decide +kernel,by decide +kernel⟩
  exact Segment.close l (Segment.extend h sat) (by decide +kernel)

end Db666.ThetaT.LBatch.Q.Tests
