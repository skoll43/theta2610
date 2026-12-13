import WHolds

/-! Test composition of packed histories and rejection of changed rows. -/

namespace Db666.ThetaT.LBatch.W.Tests

private def db : List Nat := [0x1400030200001, 0x20100002, 0x40100003]
private def first : List LratStep := [.addRup 4 [posLit 2] [1,2]]
private def made : List Nat := [0x50100004]
private def last : List LratStep := [.addRup 5 [] [4,3]]
private def need : List Nat := [0x50100004, 0x40100003]

example : db.map Packed.entry =
    [(1,[posLit 1,posLit 2]), (2,[negLit 1]), (3,[negLit 2])] := by decide +kernel

-- Neither the history nor its published outputs can change signs or identifiers.
example : need.isSublist db = false := by decide +kernel
example : [0x40100004].isSublist (made ++ db) = false := by decide +kernel
example : [0x50100006].isSublist (made ++ db) = false := by decide +kernel
example : (made ++ made).isSublist (made ++ db) = false := by decide +kernel
example : LRup.outputs first ≠ [Packed.entry 0x40100004] := by decide +kernel
example : LRup.outputs first ≠ [Packed.entry 0x50100006] := by decide +kernel
example : LRup.outputs first ≠ [Packed.entry 5] := by decide +kernel
example : LRup.segment (need.map Packed.entry) [.addRup 5 [] [4]] = false := by decide +kernel

example (a : Assign) (sat : Holds a db) : False := by
  have one := extend (needs := db.take 2) (made := made) (steps := first)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) sat
  have two := extend (needs := need) (made := [5]) (steps := last)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) one
  exact close (n := 5) two (by decide +kernel) (by decide +kernel)

end Db666.ThetaT.LBatch.W.Tests
