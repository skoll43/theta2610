import WSource
import C26Origin
import C26O
import C26K
import C26D
import C26Claw
import C26Tri

/-! Exact coverage by the six families of geometric inputs. -/

namespace Db666.ThetaT.LBatch.C26

open D2Geometry SphereReduction KSignedSum Theta2610Encoder

def symRows : ClauseDB :=
  [(484755, [negLit 1, posLit 19, posLit 103131]),
   (484757, [negLit 103131, negLit 2, negLit 18]),
   (484759, [negLit 103131, posLit 2, negLit 18, posLit 103132]),
   (484760, [negLit 103132, negLit 3, negLit 17])]

theorem symPos : Span (ThetaSym.block 103131) 484753 484781 symRows :=
  Span.of_fits rfl (by decide +kernel)

def sources : ClauseDB :=
  (oRows ++ kRows ++ dRows) ++ (clawRows ++ (symRows ++ tRows))

set_option maxHeartbeats 120000000
set_option maxRecDepth 131072

theorem exact_sources : table = sources := beq_iff_eq.mp (by decide +kernel)

theorem counts :
    table.length = 17330 ∧ oRows.length = 1214 ∧ kRows.length = 5845 ∧
    dRows.length = 8591 ∧ clawRows.length = 1643 ∧ symRows.length = 4 ∧
    tRows.length = 33 := by
  decide +kernel

theorem prefix_span : Span archivedPrefix 0 324141 (oRows ++ kRows ++ dRows) :=
  W.span_of_parts oPos kPos dPos

private theorem bounded :
    (clawRows.all fun r => r.2.all fun l => decide (l.var < 103131)) = true := by
  decide +kernel

theorem assignment {U : Drawing} {B : R3.Chart U} (ready : ThetaSym.Ready B)
    (parity : SatisfiesAllTris (primaryAssign (R3.read B)) graphs) :
    ∃ g, Agrees 1939 (primaryAssign (R3.read B)) g ∧ dbEval g table = true := by
  rw [exact_sources]
  exact W.from_sources prefix_span claw_sat bounded symPos tri_sat ready parity

end Db666.ThetaT.LBatch.C26
