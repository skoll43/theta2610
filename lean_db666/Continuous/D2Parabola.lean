import D2SystemFans
import D2TripodBoundary

/-!
# A curved example of alternating arms

The graph of the square function and the vertical axis meet once. An
isotopy subtracts the graph from the second coordinate, reducing the
four turns at the intersection to determinants of coordinate vectors.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry.Parabola

open D2Plane

noncomputable section

def half : I := ⟨1 / 2, by norm_num⟩

theorem mid : 0 < half ∧ half < 1 := by
  change (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1
  norm_num

def path : Bool → I → Plane
  | false, t => ((t : ℝ) - half, ((t : ℝ) - half)^2)
  | true, t => (0, (t : ℝ) - half)

private theorem meet {t u : I} (h : path false t = path true u) :
    t = half ∧ u = half := by
  have te : t = half := Subtype.ext (sub_eq_zero.mp (congrArg Prod.fst h))
  subst t
  simp only [path, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Prod.mk.injEq, true_and] at h
  exact ⟨rfl, Subtype.ext (sub_eq_zero.mp h.symm)⟩

def A : ArcSystem Bool where
  f := path
  mesh _ := {0, half, 1}
  zero _ := by simp
  one _ := by simp
  cont := by
    intro e
    cases e <;> unfold path <;> fun_prop
  inj := by
    intro e t u h
    cases e
    · exact Subtype.ext (sub_left_inj.mp (congrArg Prod.fst h))
    · exact Subtype.ext (sub_left_inj.mp (congrArg Prod.snd h))
  hit := by
    intro e d t u ne h
    cases e <;> cases d
    · exact (ne rfl).elim
    · simp [(meet h).1]
    · simp [(meet h.symm).2]
    · exact (ne rfl).elim

theorem at_half (e : Bool) : A.f e half = 0 := by
  cases e <;> apply Prod.ext <;> simp [A, path]

theorem zero_iff (e : Bool) (t : I) : A.f e t = 0 ↔ t = half :=
  ⟨fun eq => A.inj e (eq.trans (at_half e).symm), fun eq => eq.symm ▸ at_half e⟩

/-- Even the shortest nontrivial interval to the right of the crossing
has two different secant slopes, ruling out a finite linear cover. -/
theorem curved : ¬ Nonempty (Polyline (A.f false)) := by
  rintro ⟨P⟩
  obtain ⟨w, hw, d, line⟩ := P.right mid.2
  obtain ⟨z, hz, zw⟩ := exists_between hw.1
  have slope (t : I) (ht : half < t) (tw : t ≤ w) : (t : ℝ) - half = d.2 := by
    have h := congrArg Prod.snd (line t ⟨ht.le, tw⟩)
    rw [at_half] at h
    change ((t : ℝ) - half)^2 = 0 + ((t : ℝ) - half) * d.2 at h
    rw [sq, zero_add] at h
    exact mul_left_cancel₀ (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr ht.ne')) h
  exact zw.ne (Subtype.ext (sub_left_inj.mp
    ((slope z hz zw.le).trans (slope w hw.1 le_rfl).symm)))

private def outgoing (e : Bool) : A.Arm :=
  ⟨⟨e, half, 1, by
    refine ⟨by simp [A], by simp [A], mid.2, ?_⟩
    intro t ht mem
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact mid.1.not_gt mem.1
    · exact lt_irrefl _ mem.1
    · exact lt_irrefl _ mem.2⟩, false⟩

private def incoming (e : Bool) : A.Arm :=
  ⟨⟨e, 0, half, by
    refine ⟨by simp [A], by simp [A], mid.1, ?_⟩
    intro t ht mem
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lt_irrefl _ mem.1
    · exact lt_irrefl _ mem.2
    · exact mid.2.not_gt mem.2⟩, true⟩

private def arm : Fin 4 → A.Arm :=
  ![outgoing false, incoming true, incoming false, outgoing true]

private theorem four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

private theorem distinct : Function.Injective arm := by
  let code (a : A.Arm) : Fin 4 :=
    if a.gap.e then (if a.side then 1 else 3) else (if a.side then 2 else 0)
  have left : Function.LeftInverse code arm := by
    intro i
    rcases four i with rfl | rfl | rfl | rfl <;> rfl
  exact left.injective

private theorem root (i : Fin 4) : (arm i).path A.f 0 = 0 := by
  rw [ArcSystem.Arm.path_zero, zero_iff]
  rcases four i with rfl | rfl | rfl | rfl <;> rfl

private def flatten (s : I) : Plane ≃ₜ Plane where
  toFun p := (p.1, p.2 - (s : ℝ) * p.1^2)
  invFun p := (p.1, p.2 + (s : ℝ) * p.1^2)
  left_inv p := Prod.ext rfl (sub_add_cancel _ _)
  right_inv p := Prod.ext rfl (add_sub_cancel_right _ _)

private theorem iso : IsotopicToId (flatten 1) := by
  refine ⟨flatten, ?_, ?_, fun _ => rfl⟩
  · change Continuous (fun z : I × Plane => (z.2.1, z.2.2 - (z.1 : ℝ) * z.2.1^2))
    fun_prop
  · intro p
    change (p.1, p.2 - (0 : ℝ) * p.1^2) = p
    simp

private def axis (e : Bool) : Plane := if e then (0, 1) else (1, 0)

private theorem flat (e : Bool) (t : I) :
    flatten 1 (A.f e t) = ((t : ℝ) - half) • axis e := by
  cases e <;> apply Prod.ext <;> simp [flatten, A, path, axis]

private theorem toward_out (e : Bool) :
    StartsToward (flatten 1 ∘ (outgoing e).path A.f) 0 1 (axis e) := by
  apply (outgoing e).toward (f := fun b => flatten 1 ∘ A.f b)
  change StartsToward (flatten 1 ∘ A.f e) half 1 (axis e)
  filter_upwards with t mem ne
  rw [uIcc_of_le mid.2.le] at mem
  refine ⟨(t : ℝ) - half, sub_pos.mpr (show half < t from mem.1.lt_of_ne ne.symm), ?_⟩
  simp [flat]

private theorem toward_in (e : Bool) :
    StartsToward (flatten 1 ∘ (incoming e).path A.f) 0 1 (-axis e) := by
  apply (incoming e).toward (f := fun b => flatten 1 ∘ A.f b)
  change StartsToward (flatten 1 ∘ A.f e) half 0 (-axis e)
  filter_upwards with t mem ne
  rw [uIcc_comm, uIcc_of_le mid.1.le] at mem
  refine ⟨(half : ℝ) - t, sub_pos.mpr (show t < half from mem.2.lt_of_ne ne), ?_⟩
  simp [flat, ← neg_smul, neg_sub]

private def ray : Fin 4 → Plane := ![axis false, -axis true, -axis false, axis true]

private theorem toward (i : Fin 4) :
    StartsToward (flatten 1 ∘ (arm i).path A.f) 0 1 (ray i) := by
  rcases four i with rfl | rfl | rfl | rfl
  · exact toward_out false
  · exact toward_in true
  · exact toward_in false
  · exact toward_out true

private theorem clockwise {i j k : Fin 4} (ij : i < j) (jk : j < k) :
    CycleCW (ray i) (ray j) (ray k) := by
  have choices : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
      (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by omega
  rcases choices with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals norm_num [CycleCW, det, ray, axis]

/-- The four half-gaps are positively ordered by their tripod turns.
The two directions on each curve occupy opposite positions. -/
theorem alternating : A.Alternates 0 := by
  refine ⟨arm, ?_, ?_⟩
  · intro i j k ij jk
    have tr := (arm i).tripod (arm j) (arm k) (distinct.ne ij.ne) (distinct.ne jk.ne)
      (distinct.ne (ij.trans jk).ne') ((root i).trans (root j).symm)
      ((root j).trans (root k).symm)
    refine ⟨tr, ?_⟩
    rw [← tr.turn_map iso]
    exact ((tr.map (flatten 1)).germ_turn (toward i) (toward j) (toward k)).mpr
      (clockwise ij jk)
  · intro e t hit
    obtain rfl := (zero_iff e t).mp hit
    cases e
    · exact ⟨0, 2, rfl, rfl, rfl, mid.2, rfl, rfl, mid.1⟩
    · exact ⟨3, 1, rfl, rfl, rfl, mid.2, rfl, rfl, mid.1⟩

end

end Db666.D2Geometry.Parabola
