import LBridge

/-!
# Construct one model for the inputs of a local proof

The selected order, K, D2, three-spoke, symmetry and triangle rows can vary
from one proof to another. Require an exact prefix span, a common extension
for both poles, a symmetry span and soundness of the chosen triangle rows.
-/

namespace Db666.ThetaT.LBatch.W

open D2Geometry SphereReduction KCompare KSignedSum Theta2610Encoder

theorem span_of_parts {o k d : ClauseDB}
    (ho : Span orderCNF 0 15288 o)
    (hk : Span (family false).cnf 15288 249455 k)
    (hd : Span (PairFamily.run false (PairFamily.archivedCuts false) 49771).cnf
      249455 324141 d) :
    Span archivedPrefix 0 324141 (o ++ k ++ d) := by
  have join (x : FamilyOutput) (y : Nat → PairFamily.Output)
      (hx : Span x.cnf 15288 249455 k) (next : x.next = 49771)
      (hy : Span (y 49771).cnf 249455 324141 d) :
      Span (orderCNF ++ x.cnf ++ (y x.next).cnf) 0 324141 (o ++ k ++ d) := by
    rw [next]
    exact (ho.append hx).append hy
  exact join (family false) (PairFamily.run false (PairFamily.archivedCuts false))
    hk LBatch.kPos.2 hd

private theorem stable {rows : ClauseDB}
    (bounded : (rows.all fun r => r.2.all fun l => decide (l.var < 103131)) = true)
    {b g : Assign} (sat : dbEval b rows = true)
    (keep : Agrees 103131 b g) : dbEval g rows = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨l,hl,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp sat r hr)
  have lo := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp bounded r hr) l hl)
  exact List.any_eq_true.mpr ⟨l,hl,by simpa only [Lit.eval,keep _ lo] using h⟩

theorem from_sources {preRows spokes symRows tris : ClauseDB}
    (pref : Span archivedPrefix 0 324141 preRows)
    (claw : ∀ {a : Assign} {s : K13.Sides}, K13.Both a s → ∀ f, Agrees 1939 a f →
      ∃ g, Agrees 63593 f g ∧ dbEval g spokes = true)
    (bounded : (spokes.all fun r => r.2.all fun l => decide (l.var < 103131)) = true)
    (positions : Span (ThetaSym.block 103131) 484753 484781 symRows)
    (tri : ∀ {a : Assign}, SatisfiesAllTris a graphs → dbEval a tris = true)
    {U : Drawing} {B : R3.Chart U} (ready : ThetaSym.Ready B)
    (parity : SatisfiesAllTris (primaryAssign (R3.read B)) graphs) :
    ∃ g, Agrees 1939 (primaryAssign (R3.read B)) g ∧
      dbEval g (preRows ++ (spokes ++ (symRows ++ tris))) = true := by
  have base : PrefixModel (primaryAssign (R3.read B)) :=
    (B.prefix_of_first (Concrete.exactArcs U) (Concrete.alternating B) ready.1).2
  obtain ⟨f,old,sat,low⟩ := base
  rw [verified_prefix.2] at low
  obtain ⟨_,both⟩ := chart_both ready.1
  obtain ⟨b,fixed,spokeSat⟩ := claw both f old
  have same := keep_next old (show 1939 ≤ 63593 by decide) fixed
  have eq : R3.bits b = R3.signs (R3.read B) := funext fun i => same (i.val+1) (by omega)
  obtain ⟨g,preserve,sym⟩ := (ThetaSym.projection 103131 (by decide) b).mpr (eq.symm ▸ ready.2.2)
  have pri := keep_next same (show 1939 ≤ 103131 by decide) preserve
  have pre := pref.sat ((low.congr (keep_next fixed (by decide) preserve)).trans sat)
  exact ⟨g,pri,sat_append pre (sat_append (stable bounded spokeSat preserve)
    (sat_append (positions.sat sym) (tri (stable_triangles pri parity))))⟩

end Db666.ThetaT.LBatch.W
