import LBridge
import QOrigin
import QO
import QK
import QD
import QClaw
import QTri

/-!
# A shared assignment for the input rows of the new certificate

Use the actual prefix up to and including D2. The two-pole laws extend
this assignment through the selected three-spoke checks. The chosen
signs supply the symmetry suffix, and parity supplies the requested cuts.
-/

namespace Db666.ThetaT.LBatch.Q

open D2Geometry SphereReduction KCompare KSignedSum Theta2610Encoder

def symmetry : ClauseDB :=
  ((ThetaSym.block 103131).zipIdx 484754).map Prod.swap

def sources : ClauseDB :=
  (oRows ++ kRows ++ dRows) ++ (clawRows ++ (symmetry ++ tRows))

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

theorem agrees_with_sources : table.isSublist sources = true := by decide +kernel

theorem counts :
    table.length = 7460 ∧ oRows.length = 409 ∧ kRows.length = 2687 ∧
    dRows.length = 3604 ∧ clawRows.length = 738 ∧ tRows.length = 15 := by
  decide +kernel

private theorem join_spans (k : FamilyOutput) (d : Nat → PairFamily.Output)
    (hk : Span k.cnf 15288 249455 kRows) (nextK : k.next = 49771)
    (hd : Span (d 49771).cnf 249455 324141 dRows) :
    Span (orderCNF ++ k.cnf ++ (d k.next).cnf) 0 324141 (oRows ++ kRows ++ dRows) := by
  rw [nextK]
  exact (oPos.append hk).append hd

theorem prefix_span : Span archivedPrefix 0 324141 (oRows ++ kRows ++ dRows) :=
  join_spans (family false) (PairFamily.run false (PairFamily.archivedCuts false))
    kPos LBatch.kPos.2 dPos

private theorem sym_sat {g : Assign} (h : (ThetaSym.block 103131).eval g = true) :
    dbEval g symmetry = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨⟨c,i⟩,mem,rfl⟩ := List.mem_map.mp hr
  apply List.all_eq_true.mp h
  change c ∈ ThetaSym.block 103131
  rw [(List.mem_zipIdx mem).2.2]
  exact List.getElem_mem _

private theorem claw_bounded :
    (clawRows.all fun r => r.2.all fun l => decide (l.var < 103131)) = true := by
  decide +kernel

private theorem claw_stable {b g : Assign} (sat : dbEval b clawRows = true)
    (keep : Agrees 103131 b g) : dbEval g clawRows = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨l,hl,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp sat r hr)
  have lo := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp claw_bounded r hr) l hl)
  exact List.any_eq_true.mpr ⟨l,hl,by simpa only [Lit.eval,keep _ lo] using h⟩

theorem assignment {U : Drawing} {B : R3.Chart U} (ready : ThetaSym.Ready B)
    (parity : SatisfiesAllTris (primaryAssign (R3.read B)) graphs) :
    ∃ g, Agrees 1939 (primaryAssign (R3.read B)) g ∧ dbEval g table = true := by
  have base : PrefixModel (primaryAssign (R3.read B)) :=
    (B.prefix_of_first (Concrete.exactArcs U) (Concrete.alternating B) ready.1).2
  obtain ⟨f,old,sat,low⟩ := base
  rw [verified_prefix.2] at low
  obtain ⟨_,both⟩ := chart_both ready.1
  obtain ⟨b,fixed,spokes⟩ := claw_sat both f old
  have same := keep_next old (show 1939 ≤ 63593 by decide) fixed
  have eq : R3.bits b = R3.signs (R3.read B) := funext fun i => same (i.val+1) (by omega)
  obtain ⟨g,preserve,sym⟩ := (ThetaSym.projection 103131 (by decide) b).mpr (eq.symm ▸ ready.2.2)
  have pri := keep_next same (show 1939 ≤ 103131 by decide) preserve
  have pre := prefix_span.sat ((low.congr (keep_next fixed (by decide) preserve)).trans sat)
  have selectedSat : dbEval g sources = true :=
    sat_append pre (sat_append (claw_stable spokes preserve)
      (sat_append (sym_sat sym) (tri_sat (stable_triangles pri parity))))
  exact ⟨g,pri,List.all_eq_true.mpr fun r hr => List.all_eq_true.mp selectedSat r
    ((List.isSublist_iff_sublist.mp agrees_with_sources).subset hr)⟩

end Db666.ThetaT.LBatch.Q
