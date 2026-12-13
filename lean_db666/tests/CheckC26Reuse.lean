import C26Database

/-! Reuse accepts a different order and extra units, and rejects missing signs. -/

namespace Db666.ThetaT.LBatch.C26

open Reuse

example : extendsCube B.left97.2 unitCube = true := by decide +kernel
example : extendsCube B.right117.2 unitCube = true := by decide +kernel
example : extendsCube B.pair unitCube = true := by decide +kernel
example : extendsCube [negLit 19, posLit 96, negLit 28, posLit 5] unitCube = false := by
  decide +kernel
example : extendsCube [negLit 19, posLit 96, negLit 28, posLit 5, posLit 14] unitCube = false := by
  decide +kernel
example : extendsCube [negLit 19, posLit 96, negLit 28, posLit 5, posLit 5] unitCube = false := by
  decide +kernel
example : extendsCube [negLit 14, posLit 5, negLit 28, negLit 19, posLit 96] unitCube = true := by
  decide +kernel

example (ws : List TCutWitness) : base false ws = generated ws := rfl
example (ws : List TCutWitness) : base true ws = (generated ws).push (some cut) := rfl
example : blockId B.pair = 26 := catalogue.2
example : B.pair ∉ blocks := block_partition.2.2
example {a : Assign} (h : B.Covers blocks a) : cut.eval a = true := redundant h
example {cs} (h : Exact cs) : 63 ≤ cs.length := optimal.2.2 _ h

end Db666.ThetaT.LBatch.C26
