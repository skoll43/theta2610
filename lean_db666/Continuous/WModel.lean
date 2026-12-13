import WSource
import WOrigin
import WO
import WK
import WD
import WClaw
import WTri

/-! Exact coverage by the six families of geometric inputs. -/

namespace Db666.ThetaT.LBatch.W

open D2Geometry SphereReduction KSignedSum Theta2610Encoder

def symRows : ClauseDB :=
  [(484754, [negLit 1, negLit 19]),
   (484756, [posLit 1, negLit 19, posLit 103131]),
   (484757, [negLit 103131, negLit 2, negLit 18]),
   (484758, [negLit 103131, negLit 2, posLit 18, posLit 103132]),
   (484759, [negLit 103131, posLit 2, negLit 18, posLit 103132]),
   (484760, [negLit 103132, negLit 3, negLit 17]),
   (484761, [negLit 103132, negLit 3, posLit 17, posLit 103133]),
   (484765, [negLit 103133, posLit 4, negLit 16, posLit 103134]),
   (484767, [negLit 103134, negLit 5, posLit 15, posLit 103135]),
   (484769, [negLit 103135, negLit 6, negLit 28]),
   (484770, [negLit 103135, negLit 6, posLit 28, posLit 103136]),
   (484771, [negLit 103135, posLit 6, negLit 28, posLit 103136]),
   (484772, [negLit 103136, negLit 7, negLit 27]),
   (484773, [negLit 103136, negLit 7, posLit 27, posLit 103137]),
   (484774, [negLit 103136, posLit 7, negLit 27, posLit 103137]),
   (484775, [negLit 103137, negLit 8, negLit 26]),
   (484776, [negLit 103137, negLit 8, posLit 26, posLit 103138]),
   (484777, [negLit 103137, posLit 8, negLit 26, posLit 103138]),
   (484778, [negLit 103138, negLit 9, negLit 25]),
   (484780, [negLit 103138, posLit 9, negLit 25, posLit 103139]),
   (484781, [negLit 103139, negLit 10, negLit 24])]

theorem symPos : Span (ThetaSym.block 103131) 484753 484781 symRows :=
  Span.of_fits rfl (by decide +kernel)

def sources : ClauseDB :=
  (oRows ++ kRows ++ dRows) ++ (clawRows ++ (symRows ++ tRows))

set_option maxHeartbeats 120000000
set_option maxRecDepth 131072

theorem exact_sources : table = sources := beq_iff_eq.mp (by decide +kernel)

theorem counts :
    table.length = 14202 ∧ oRows.length = 947 ∧ kRows.length = 4756 ∧
    dRows.length = 7012 ∧ clawRows.length = 1432 ∧ symRows.length = 21 ∧
    tRows.length = 34 := by
  decide +kernel

theorem prefix_span : Span archivedPrefix 0 324141 (oRows ++ kRows ++ dRows) :=
  span_of_parts oPos kPos dPos

private theorem bounded :
    (clawRows.all fun r => r.2.all fun l => decide (l.var < 103131)) = true := by
  decide +kernel

theorem assignment {U : Drawing} {B : R3.Chart U} (ready : ThetaSym.Ready B)
    (parity : SatisfiesAllTris (primaryAssign (R3.read B)) graphs) :
    ∃ g, Agrees 1939 (primaryAssign (R3.read B)) g ∧ dbEval g table = true := by
  rw [exact_sources]
  exact from_sources prefix_span claw_sat bounded symPos tri_sat ready parity

end Db666.ThetaT.LBatch.W
