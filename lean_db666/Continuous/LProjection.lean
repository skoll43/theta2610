import LBatch
import LGeometry
import LRows
import LSpan

/-!
# A model for the requested rows with the same primary variables

The symmetry variables are local. They can be allocated at the recorded
IDs by applying the symmetry projection to the chosen signs. The selected
T witnesses depend only on the primary variables.
-/

namespace Db666.ThetaT.LBatch

open KSignedSum KCompare Theta2610Encoder D2Geometry

theorem Span.sat {cs : CNF} {lo hi : Nat} {rows : ClauseDB} {g : Assign}
    (s : Span cs lo hi rows) (sat : cs.eval g = true) : dbEval g rows = true :=
  List.all_eq_true.mpr fun r hr =>
    List.all_eq_true.mp sat r.2 (List.mem_of_getElem? (s.atRow r hr).2)

theorem sat_append {g : Assign} {l r : ClauseDB}
    (x : dbEval g l = true) (y : dbEval g r = true) : dbEval g (l ++ r) = true := by
  simpa only [dbEval, List.all_append, Bool.and_eq_true] using And.intro x y

theorem sym_pos : Span (ThetaSym.block 103131) 484753 484781 symSource :=
  Span.of_fits rfl (by decide +kernel)

theorem tri_eq : triSource = selected.map (fun p => (p.1,p.2.clause)) := by decide +kernel

theorem tri_sat {g : Assign} (h : SatisfiesAllTris g graphs) : dbEval g triSource = true := by
  rw [tri_eq]
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  exact verifyAllTCuts_sound six_valid g h p.2 (List.mem_map_of_mem hp)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem spoke_low :
    (spokeSource.all fun r => r.2.all fun l => decide (l.var < 103131)) = true := by
  decide +kernel

private theorem spoke_stable {f g : Assign} (sat : dbEval f spokeSource = true)
    (keep : Agrees 103131 f g) : dbEval g spokeSource = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨l,hl,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp sat r hr)
  have lo := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp spoke_low r hr) l hl)
  exact List.any_eq_true.mpr ⟨l,hl,by simpa only [Lit.eval,keep _ lo] using h⟩

/-- The prefix uses the actual generator. The three-spoke block only has
to realize the requested rows, preserving the entire previous assignment. -/
theorem extend_sources {a : Assign}
    (preRows : Span archivedPrefix 0 324141 (orderSource ++ cutSource ++ pairSource))
    (limit : prefixNext false (PairFamily.archivedCuts false) = 63593)
    (claw : ∀ f, Agrees 1939 a f → ∃ g, Agrees 63593 f g ∧ dbEval g spokeSource = true)
    (base : PrefixModel a) (choice : ThetaSym.Chosen (R3.bits a))
    (parity : SatisfiesAllTris a graphs) :
    ∃ g, Agrees 1939 a g ∧ dbEval g sourceRows = true := by
  obtain ⟨f,old,sat,low⟩ := base
  rw [limit] at low
  obtain ⟨b,fixed,spokes⟩ := claw f old
  have same := keep_next old (show 1939 ≤ 63593 by decide) fixed
  have eq : R3.bits b = R3.bits a := funext fun i => same (i.val+1) (by omega)
  obtain ⟨g,preserve,sym⟩ := (ThetaSym.projection 103131 (by decide) b).mpr (eq.symm ▸ choice)
  have pri := keep_next same (show 1939 ≤ 103131 by decide) preserve
  have pre := preRows.sat ((low.congr (keep_next fixed (by decide) preserve)).trans sat)
  refine ⟨g,pri,?_⟩
  rw [sourceRows, ← List.append_assoc orderSource, ← List.append_assoc]
  exact sat_append pre (sat_append (spoke_stable spokes preserve)
    (sat_append (sym_pos.sat sym) (tri_sat (stable_triangles pri parity))))

end Db666.ThetaT.LBatch
