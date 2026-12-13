import D2PlaneSystem

/-!
# Four local arms at a mandatory crossing

An interior mesh mark has a half-gap in each parameter direction.
At the common point of two independent edges these give four arms.
Exact incidence and exclusion of triple intersections account for every
visit to this point. Only the signs of the four tripod turns are left
as a local geometric test.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane D2Incidence ContinuousCrossingOrder

private theorem through_mark {E : Type} (D : ArcSystem E) (e : E) (t : I)
    (mark : t ∈ D.mesh e) (mid : 0 < t ∧ t < 1) (out : Bool) :
    ∃ i : D.Arm, i.gap.e = e ∧ i.start = t ∧ i.side = !out ∧
      (if out then t < i.stop else i.stop < t) := by
  cases out
  · let s := (D.mesh e).filter fun z => z < t
    have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨D.zero e, mid.1⟩⟩
    let a := s.max' hs
    have ha : a ∈ D.mesh e ∧ a < t := Finset.mem_filter.mp (s.max'_mem hs)
    have seq : Consecutive (D.mesh e) a t := by
      refine ⟨ha.1, mark, ha.2, ?_⟩
      intro z hz h
      exact h.1.not_ge (s.le_max' z (Finset.mem_filter.mpr ⟨hz, h.2⟩))
    exact ⟨⟨⟨e, a, t, seq⟩, true⟩, rfl, rfl, rfl, ha.2⟩
  · let s := (D.mesh e).filter fun z => t < z
    have hs : s.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨D.one e, mid.2⟩⟩
    let b := s.min' hs
    have hb : b ∈ D.mesh e ∧ t < b := Finset.mem_filter.mp (s.min'_mem hs)
    have seq : Consecutive (D.mesh e) t b := by
      refine ⟨mark, hb.1, hb.2, ?_⟩
      intro z hz h
      exact h.2.not_ge (s.min'_le z (Finset.mem_filter.mpr ⟨hz, h.1⟩))
    exact ⟨⟨⟨e, t, b, seq⟩, false⟩, rfl, rfl, rfl, hb.2⟩

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T}

namespace PlaneFamily

variable (A : PlaneFamily P) (exactArcs : ExactArcs T)

private theorem crossed_ne {e d : Fin G.numEdges} (hc : G.mustCross e d = true) :
    e ≠ d := by
  rintro rfl
  rw [G.mustCross_irrefl] at hc
  contradiction

theorem crossing_center {e d : Fin G.numEdges} (hc : G.mustCross e d = true) :
    A.path e (P.crossingParameter e d hc) =
      A.path d (P.crossingParameter d e ((G.mustCross_symm d e).trans hc)) := by
  have he := S.transverse_in_interior _ _ _ (P.crossingParameter_spec e d hc)
  have hd := S.transverse_in_interior _ _ _
    (P.crossingParameter_spec d e ((G.mustCross_symm d e).trans hc))
  exact A.path_eq.mpr (T.disjoint_unique_intersection e d _ _ hc he.1 he.2 hd.2 hd.1)

include exactArcs in
theorem crossing_visits {e d : Fin G.numEdges} (hc : G.mustCross e d = true)
    {g : Fin G.numEdges} {t : I} (hit : A.path g t = A.path e (P.crossingParameter e d hc)) :
    (g = e ∧ t = P.crossingParameter e d hc) ∨
    (g = d ∧ t = P.crossingParameter d e ((G.mustCross_symm d e).trans hc)) := by
  by_cases a : g = e
  · subst g
    exact .inl ⟨rfl, A.injective e hit⟩
  by_cases b : g = d
  · subst g
    exact .inr ⟨rfl, A.injective d (hit.trans (A.crossing_center hc))⟩
  have mid := S.transverse_in_interior _ _ _ (P.crossingParameter_spec e d hc)
  have on := (range_iff P exactArcs g _).mp ⟨t, A.path_eq.mp hit⟩
  rcases on with first | last | inside
  · exact (T.edge_no_extra_vertex e (G.endpoints g).1 (first ▸ mid.1)).elim
  · exact (T.edge_no_extra_vertex e (G.endpoints g).2 (last ▸ mid.1)).elim
  · exact (T.no_triple_crossing e d g _ (crossed_ne hc) (Ne.symm a) (Ne.symm b)
      mid.1 mid.2 inside).elim

variable (e d : Fin G.numEdges) (hc : G.mustCross e d = true)

noncomputable def crossingArm (out : Bool) : (A.system exactArcs).Arm :=
  (through_mark (A.system exactArcs) e _ (A.crossing_mem hc)
    (P.crossingParameter_interior e d hc) out).choose

theorem crossingArm_spec (out : Bool) :
    (A.crossingArm exactArcs e d hc out).gap.e = e ∧
    (A.crossingArm exactArcs e d hc out).start = P.crossingParameter e d hc ∧
    (A.crossingArm exactArcs e d hc out).side = !out ∧
    (if out then P.crossingParameter e d hc < (A.crossingArm exactArcs e d hc out).stop
     else (A.crossingArm exactArcs e d hc out).stop < P.crossingParameter e d hc) :=
  (through_mark (A.system exactArcs) e _ (A.crossing_mem hc)
    (P.crossingParameter_interior e d hc) out).choose_spec

/-- The two possible alternating orders starting in the increasing
direction of the first edge. Reversal exchanges the two arms of the second. -/
noncomputable def crossingArms (rev : Bool) : Fin 4 → (A.system exactArcs).Arm
  | 0 => A.crossingArm exactArcs e d hc true
  | 1 => A.crossingArm exactArcs d e ((G.mustCross_symm d e).trans hc) (!rev)
  | 2 => A.crossingArm exactArcs e d hc false
  | 3 => A.crossingArm exactArcs d e ((G.mustCross_symm d e).trans hc) rev

private theorem four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

variable (rev : Bool)

theorem crossingArms_injective : Function.Injective (A.crossingArms exactArcs e d hc rev) := by
  have edge (f g) (h : G.mustCross f g = true) (b : Bool) :=
    (A.crossingArm_spec exactArcs f g h b).1
  have side (f g) (h : G.mustCross f g = true) (b : Bool) :=
    (A.crossingArm_spec exactArcs f g h b).2.2.1
  have ne := crossed_ne hc
  intro i j eq
  have code := congrArg (fun a : (A.system exactArcs).Arm => (a.gap.e, a.side)) eq
  rcases four i with rfl | rfl | rfl | rfl <;>
    rcases four j with rfl | rfl | rfl | rfl <;>
    first | rfl | simp [crossingArms, edge, side, ne, ne.symm] at code

theorem crossingArms_root (i : Fin 4) :
    (A.crossingArms exactArcs e d hc rev i).path (A.system exactArcs).f 0 =
      A.path e (P.crossingParameter e d hc) := by
  have edge (f g) (h : G.mustCross f g = true) (b : Bool) :=
    (A.crossingArm_spec exactArcs f g h b).1
  have start (f g) (h : G.mustCross f g = true) (b : Bool) :=
    (A.crossingArm_spec exactArcs f g h b).2.1
  rw [ArcSystem.Arm.path_zero]
  change A.path _ _ = _
  rcases four i with rfl | rfl | rfl | rfl <;>
    simp only [crossingArms, edge, start, ← A.crossing_center hc]

theorem crossing_tripod (i j k : Fin 4) (ij : i < j) (jk : j < k) :
    Tripod ((A.crossingArms exactArcs e d hc rev i).path (A.system exactArcs).f)
      ((A.crossingArms exactArcs e d hc rev j).path (A.system exactArcs).f)
      ((A.crossingArms exactArcs e d hc rev k).path (A.system exactArcs).f) := by
  have inj := A.crossingArms_injective exactArcs e d hc rev
  have root := A.crossingArms_root exactArcs e d hc rev
  exact ArcSystem.Arm.tripod _ _ _ (inj.ne ij.ne) (inj.ne jk.ne)
    (inj.ne (ij.trans jk).ne') ((root i).trans (root j).symm) ((root j).trans (root k).symm)

theorem crossing_opposites (g : Fin G.numEdges) (t : I)
    (hit : A.path g t = A.path e (P.crossingParameter e d hc)) :
    let a := A.crossingArms exactArcs e d hc rev
    ∃ i j : Fin 4, j = i + 2 ∧
      (a i).gap.e = g ∧ (a i).start = t ∧ t < (a i).stop ∧
      (a j).gap.e = g ∧ (a j).start = t ∧ (a j).stop < t := by
  rcases A.crossing_visits exactArcs hc hit with ⟨eg, et⟩ | ⟨eg, et⟩
  · subst g t
    have p := A.crossingArm_spec exactArcs e d hc true
    have m := A.crossingArm_spec exactArcs e d hc false
    exact ⟨0, 2, by decide, p.1, p.2.1, p.2.2.2, m.1, m.2.1, m.2.2.2⟩
  · subst g t
    have p := A.crossingArm_spec exactArcs d e ((G.mustCross_symm d e).trans hc) true
    have m := A.crossingArm_spec exactArcs d e ((G.mustCross_symm d e).trans hc) false
    cases rev
    · exact ⟨1, 3, by decide, p.1, p.2.1, p.2.2.2, m.1, m.2.1, m.2.2.2⟩
    · exact ⟨3, 1, by decide, p.1, p.2.1, p.2.2.2, m.1, m.2.1, m.2.2.2⟩

/-- Each crossing can have its own choice of clockwise order. -/
def CrossingTurns : Prop :=
  ∀ e d (hc : G.mustCross e d = true), ∃ rev : Bool,
    ∀ i j k (ij : i < j) (jk : j < k),
      0 < (A.crossing_tripod exactArcs e d hc rev i j k ij jk).turn

theorem alternating_of_turns (h : A.CrossingTurns exactArcs) : A.Alternating exactArcs := by
  rintro p ⟨e, d, hc, rfl⟩
  obtain ⟨rev, ordered⟩ := h e d hc
  exact ⟨A.crossingArms exactArcs e d hc rev,
    fun i j k ij jk =>
      ⟨A.crossing_tripod exactArcs e d hc rev i j k ij jk, ordered i j k ij jk⟩,
    A.crossing_opposites exactArcs e d hc rev⟩

end PlaneFamily
end Db666.D2Geometry
