import WProof

/-!
Local proof, independent of the geometric modules. The final file comparison
is optional. The spherical reduction uses W.assignment to supply the inputs.
-/

namespace Db666.ThetaT.LBatch.W

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

theorem tree_item :
    item = (23, [posLit 19, negLit 87, negLit 1917, posLit 5, posLit 14, negLit 15, posLit 20]) ∧
    item ∈ theta2610IndexedLeaves293 := by decide +kernel

def hasRows (db : FastClauseDB) : Bool :=
  table.all fun r => db[r.1]? == some (some r.2)

theorem on_database {db : FastClauseDB} {a : Assign}
    (present : hasRows db = true) (sat : fastDbEval a db) :
    ¬ cubeSat a item.2 = true := by
  refine fun cube => contradicts ?_ cube
  apply List.all_eq_true.mpr
  intro r hr
  exact sat _ _ (beq_iff_eq.mp (List.all_eq_true.mp present r hr))

#print axioms tree_item
#print axioms contradicts
#print axioms on_database

end Db666.ThetaT.LBatch.W

open Db666 Db666.ThetaT.LBatch.W

def main (args : List String) : IO Unit := do
  if args.isEmpty then return
  let [path] := args | throw (IO.userError "expected a single combined.cnf")
  let (db,n,m) ← IO.ofExcept (parseDimacsCnfFast (← IO.FS.readBinFile path))
  unless n == theta2610BaseCnfVars && m == theta2610BaseCnfClauses && hasRows db do
    throw (IO.userError "missing or incorrect input rows")
  let some (k,_) := table.head? | throw (IO.userError "empty table")
  if hasRows (db.set! k none) then throw (IO.userError "accepted a removed premise")
  IO.println s!"Matched all {table.length} input clauses for leaf {item.1}. Rejected removal of clause {k}."
