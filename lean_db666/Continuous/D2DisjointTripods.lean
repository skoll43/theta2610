import D2ChordPath
import D2TripodTurn

/-!
# D2-06. The two ends of an arc disjoint from a chord

Join interior points of the two arcs, retaining the part from the last
visit to the first arc to the next visit to the second. Split the first
arc at that contact. A third arm follows the connecting path and then
the second arc, with its endpoint varying continuously along the arc.
The resulting tripods have the same turn.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

variable {f g : I → Plane} {U : Set Plane}

/-- The interior of the connecting path misses both arcs. -/
theorem disjoint_connector (pc : IsPathConnected U) (cf : Continuous f) (cg : Continuous g)
    (hf : ∃ t, f t ∈ U) (hg : ∃ t, g t ∈ U) (disj : Disjoint (range f) (range g)) :
    ∃ (i j : I) (k : Path (f i) (g j)), range k ⊆ U ∧
      (∀ t, k t ∈ range f → t = 0) ∧ (∀ t, k t ∈ range g → t = 1) := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  obtain ⟨w, hw⟩ := pc.joinedIn _ hx _ hy
  have cl : IsCompact (w ⁻¹' range f) :=
    ((isCompact_range cf).isClosed.preimage w.continuous).isCompact
  obtain ⟨u, last⟩ := cl.exists_isGreatest ⟨0, x, w.source.symm⟩
  have cr : IsCompact (Ici u ∩ w ⁻¹' range g) :=
    (isClosed_Ici.inter ((isCompact_range cg).isClosed.preimage w.continuous)).isCompact
  obtain ⟨v, first⟩ := cr.exists_isLeast ⟨1, unitInterval.le_one', y, w.target.symm⟩
  have lt : u < v := lt_of_le_of_ne first.1.1 fun eq =>
    disjoint_left.mp disj last.1 (eq.symm ▸ first.1.2)
  obtain ⟨i, hi⟩ := last.1
  obtain ⟨j, hj⟩ := first.1.2
  let k : Path (f i) (g j) :=
    ⟨⟨w ∘ chordTime u v, w.continuous.comp (chordTime_continuous u v)⟩,
      by simp [hi], by simp [hj]⟩
  refine ⟨i, j, k, range_subset_iff.mpr (fun t => hw _), ?_, ?_⟩
  · intro t ht
    have le : chordTime u v t ≤ u := last.2 ht
    apply chordTime_injective lt.ne
    rw [chordTime_zero]
    exact le_antisymm le ((uIcc_of_le lt.le ▸ chordTime_mem u v t : chordTime u v t ∈ Icc u v).1)
  · intro t ht
    have mem : chordTime u v t ∈ Icc u v := uIcc_of_le lt.le ▸ chordTime_mem u v t
    apply chordTime_injective lt.ne
    rw [chordTime_one]
    exact le_antisymm mem.2 (first.2 ⟨mem.1, ht⟩)

private theorem sweep_third {i j : I} (k : Path (f i) (g j))
    (inside : range k ⊆ U) (only : ∀ t, k t ∈ range f → t = 0)
    (cg : Continuous g) (disj : Disjoint (range f) (range g)) :
    ∃ H : I → I → Plane, Continuous (Function.uncurry H) ∧
      ∀ z, H z 0 = f i ∧ H z 1 = g z ∧ range (H z) ⊆ U ∪ range g ∧
        ∀ s, H z s ∈ range f → s = 0 := by
  let G (z : I) : Path (g j) (g z) :=
    ⟨⟨g ∘ chordTime j z, cg.comp (chordTime_continuous j z)⟩, by simp, by simp⟩
  let H := fun z => ⇑(k.trans (G z))
  have move : Continuous (fun p : I × I => chordTime j p.1 p.2) := by
    unfold chordTime
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have cont : Continuous (Function.uncurry H) :=
    Path.trans_continuous_family (a := fun _ : I => f i) (b := fun _ => g j) (c := g)
      (fun _ => k) (k.continuous.comp continuous_snd) G (cg.comp move)
  refine ⟨H, cont, fun z => ⟨(k.trans (G z)).source, (k.trans (G z)).target, ?_, ?_⟩⟩
  · unfold H
    rw [Path.trans_range]
    exact union_subset_union inside (range_subset_iff.mpr fun t => ⟨chordTime j z t, rfl⟩)
  · intro s hs
    unfold H at hs
    rw [Path.trans_apply] at hs
    split at hs
    · have eq := congrArg Subtype.val (only _ hs)
      change 2 * (s : ℝ) = 0 at eq
      exact Subtype.ext ((mul_eq_zero.mp eq).resolve_left two_ne_zero)
    · exact (disjoint_left.mp disj hs ⟨_, rfl⟩).elim

/-- Disjointness identifies the two turns based at the same interior
point of the first arc. Only the first arc needs to be injective. -/
theorem disjoint_tripods (pc : IsPathConnected U) (cf : Continuous f) (cg : Continuous g)
    (inj : Function.Injective f) (hf : ∀ t ∈ Ioo (0 : I) 1, f t ∈ U)
    (hg : ∀ t ∈ Ioo (0 : I) 1, g t ∈ U) (f₀ : f 0 ∉ U) (f₁ : f 1 ∉ U)
    (disj : Disjoint (range f) (range g)) :
    ∃ (a b h₀ h₁ : I → Plane) (t₀ : Tripod a b h₀) (t₁ : Tripod a b h₁),
      a 1 = f 0 ∧ b 1 = f 1 ∧ h₀ 1 = g 0 ∧ h₁ 1 = g 1 ∧ t₀.turn = t₁.turn ∧
      range a ⊆ range f ∧ range b ⊆ range f ∧
      range h₀ ⊆ U ∪ range g ∧ range h₁ ⊆ U ∪ range g := by
  obtain ⟨m, hm⟩ := exists_between (show (0 : I) < 1 from zero_lt_one)
  obtain ⟨i, j, k, inside, only, _⟩ :=
    disjoint_connector pc cf cg ⟨m, hf m hm⟩ ⟨m, hg m hm⟩ disj
  have root : f i ∈ U := inside ⟨0, k.source⟩
  have left : 0 < i := unitInterval.pos_iff_ne_zero.mpr (fun h => f₀ (h ▸ root))
  have right : i < 1 := unitInterval.lt_one_iff_ne_one.mpr (fun h => f₁ (h ▸ root))
  obtain ⟨H, ch, sweep⟩ := sweep_third k inside only cg disj
  let a := f ∘ chordTime i 0
  let b := f ∘ chordTime i 1
  have ca : Continuous a := cf.comp (chordTime_continuous i 0)
  have cb : Continuous b := cf.comp (chordTime_continuous i 1)
  have split : Fork a b := by
    refine ⟨by simp [a, b], fun s t eq => ?_⟩
    have eq' : chordTime i 0 s = chordTime i 1 t := inj eq
    have lo := ((chordTime_anti i 0).mpr left).antitone (unitInterval.nonneg' (t := s))
    have hi := ((chordTime_mono i 1).mpr right).monotone (unitInterval.nonneg' (t := t))
    rw [chordTime_zero] at lo hi
    have same := le_antisymm lo (eq'.symm ▸ hi)
    exact ⟨chordTime_injective left.ne' (same.trans (chordTime_zero i 0).symm),
      chordTime_injective right.ne ((eq'.symm.trans same).trans (chordTime_zero i 1).symm)⟩
  have fork (z t : I) (ne : i ≠ t) : Fork (f ∘ chordTime i t) (H z) := by
    refine ⟨by simp [(sweep z).1], fun s u eq => ?_⟩
    have zero := (sweep z).2.2.2 u ⟨chordTime i t s, eq⟩
    rw [zero, (sweep z).1] at eq
    exact ⟨chordTime_injective ne ((inj eq).trans (chordTime_zero i t).symm), zero⟩
  have tr (z : I) : Tripod a b (H z) := by
    have back := fork z 0 left.ne'
    exact ⟨ca, cb, ch.uncurry_left z, split, fork z 1 right.ne,
      back.1.symm, fun s t eq => (back.2 t s eq.symm).symm⟩
  have turn : (tr 0).turn = (tr 1).turn :=
    Tripod.turn_invariant (F := fun _ => a) (G := fun _ => b)
      (ca.comp continuous_snd) (cb.comp continuous_snd) ch tr
  exact ⟨a, b, H 0, H 1, tr 0, tr 1, by simp [a], by simp [b],
    (sweep 0).2.1, (sweep 1).2.1, turn,
    range_comp_subset_range _ _, range_comp_subset_range _ _,
    (sweep 0).2.2.1, (sweep 1).2.2.1⟩

end Db666.D2Geometry
