import R3Template

/-!
# Inserting the two Reidemeister III diagrams in a common chart

The chart need only be continuous and injective on the closed square.
Each of the six outside paths runs from its remote endpoint to its port.
The path on the right is reversed in the concatenation. Both diagrams
therefore use identical exterior parametrizations.
-/

open Set
open scoped unitInterval

namespace Db666.R3.Template

open D2Plane

noncomputable section

variable {X : Type*} [TopologicalSpace X]

structure Exterior (J : Plane → X) where
  chart : ContinuousOn J (Metric.closedBall 0 4)
  embedding : InjOn J (Metric.closedBall 0 4)
  arm : Strand → Bool → I → X
  continuous : ∀ i s, Continuous (arm i s)
  ends : ∀ i s, arm i s 1 = J (port (i,s))
  outside : ∀ i s t, t < 1 → arm i s t ∉ J '' Metric.closedBall 0 4
  separate : ∀ i s t j q u, t < 1 → u < 1 → arm i s t = arm j q u →
    i = j ∧ s = q ∧ t = u

namespace Exterior

private def low (t : I) : I := ⟨(t : ℝ)/2, by
  have h := t.2
  rw [mem_Icc] at h
  constructor <;> linarith⟩

private def high (t : I) : I := ⟨((t : ℝ)+1)/2, by
  have h := t.2
  rw [mem_Icc] at h
  constructor <;> linarith⟩

private theorem trans_low {x y z : X} (g : Path x y) (h : Path y z) (t : I) :
    (g.trans h) (low t) = g t := by
  have hi : (low t : ℝ) ≤ 1/2 := by
    change (t : ℝ)/2 ≤ 1/2
    linarith [t.2.2]
  calc
    _ = (g.trans h).extend (low t) := (Path.extend_apply _ (low t).2).symm
    _ = g.extend (t : ℝ) := by rw [Path.extend_trans_of_le_half g h hi]; congr 1; dsimp [low]; ring
    _ = _ := Path.extend_apply _ t.2

private theorem trans_high {x y z : X} (g : Path x y) (h : Path y z) (t : I) :
    (g.trans h) (high t) = h t := by
  have lo : 1/2 ≤ (high t : ℝ) := by
    change 1/2 ≤ ((t : ℝ)+1)/2
    linarith [t.2.1]
  calc
    _ = (g.trans h).extend (high t) := (Path.extend_apply _ (high t).2).symm
    _ = h.extend (t : ℝ) := by rw [Path.extend_trans_of_half_le g h lo]; congr 1; dsimp [high]; ring
    _ = _ := Path.extend_apply _ t.2

/-- The whole template occupies the second quarter of the glued path. -/
def slot (t : I) : I := low (high t)

def sideSlot (s : Bool) (t : I) : I :=
  if s then high (unitInterval.symm t) else low (low t)

theorem slot_strict : StrictMono slot := by
  intro s t h
  change (s : ℝ) < t at h
  change ((s : ℝ)+1)/2/2 < ((t : ℝ)+1)/2/2
  linarith

theorem slot_cases (t : I) :
    (∃ s u, u < 1 ∧ t = sideSlot s u) ∨ ∃ u, t = slot u := by
  have lo : 0 ≤ (t : ℝ) := t.2.1
  have hi : (t : ℝ) ≤ 1 := t.2.2
  rcases lt_or_ge (t : ℝ) (1/4) with l | l
  · refine .inl ⟨false, ⟨4 * (t : ℝ), by constructor <;> linarith⟩, ?_, Subtype.ext ?_⟩
    · change 4 * (t : ℝ) < 1
      linarith
    · dsimp [sideSlot, low]
      ring
  rcases le_or_gt (t : ℝ) (1/2) with h | h
  · refine .inr ⟨⟨4 * (t : ℝ) - 1, by constructor <;> linarith⟩, Subtype.ext ?_⟩
    dsimp [slot, low, high]
    ring
  · refine .inl ⟨true, ⟨2 - 2 * (t : ℝ), by constructor <;> linarith⟩, ?_, Subtype.ext ?_⟩
    · change 2 - 2 * (t : ℝ) < 1
      linarith
    · dsimp [sideSlot, high, unitInterval.symm]
      ring

theorem strand_mem (b : Bool) (i : Strand) (t : I) :
    strand b i t ∈ Metric.closedBall (0 : Plane) 4 := by
  rw [mem_closedBall_zero_iff]
  rcases (unitInterval.nonneg' (t := t)).eq_or_lt with h | h
  · rw [← h, show strand b i 0 = port (i,false) from endpoints b i false, port_boundary]
  rcases (unitInterval.le_one' (t := t)).eq_or_lt with e | e
  · rw [e, show strand b i 1 = port (i,true) from endpoints b i true, port_boundary]
  exact (strand_interior b i ⟨h,e⟩).le

variable {J : Plane → X} (E : Exterior J)

private def tail (i : Strand) (s : Bool) : Path (E.arm i s 0) (J (port (i,s))) :=
  ⟨⟨E.arm i s,E.continuous i s⟩,rfl,E.ends i s⟩

private def core (b : Bool) (i : Strand) : Path (J (port (i,false))) (J (port (i,true))) :=
  ⟨⟨J ∘ strand b i,E.chart.comp_continuous (strand_continuous b i) (strand_mem b i)⟩,
    congrArg J (endpoints b i false),congrArg J (endpoints b i true)⟩

def path (b : Bool) (i : Strand) : Path (E.arm i false 0) (E.arm i true 0) :=
  ((E.tail i false).trans (E.core b i)).trans (E.tail i true).symm

theorem path_slot (b : Bool) (i : Strand) (t : I) :
    E.path b i (slot t) = J (strand b i t) := by
  rw [path, slot, trans_low, trans_high]
  rfl

theorem path_side (b : Bool) (i : Strand) (s : Bool) (t : I) :
    E.path b i (sideSlot s t) = E.arm i s t := by
  cases s
  · change E.path b i (low (low t)) = _
    rw [path, trans_low, trans_low]
    rfl
  · change E.path b i (high (unitInterval.symm t)) = _
    rw [path, trans_high, Path.symm_apply, Function.comp_apply, unitInterval.symm_involutive]
    rfl

def clock (b : Bool) (i j : Strand) : I := slot (time b i j)

theorem path_clock (b : Bool) (i j : Strand) :
    E.path b i (clock b i j) = J (strand b i (time b i j)) :=
  E.path_slot b i _

theorem path_eq_iff (b : Bool) (i j : Strand) (s t : I) :
    E.path b i s = E.path b j t ↔
    (i = j ∧ s = t) ∨ (i ≠ j ∧ s = clock b i j ∧ t = clock b i j) := by
  constructor
  · intro eq
    rcases slot_cases s with ⟨a,u,hu,rfl⟩ | ⟨u,rfl⟩ <;>
      rcases slot_cases t with ⟨c,w,hw,rfl⟩ | ⟨w,rfl⟩
    · rw [path_side, path_side] at eq
      obtain ⟨rfl,rfl,rfl⟩ := E.separate _ _ _ _ _ _ hu hw eq
      exact .inl ⟨rfl,rfl⟩
    · rw [path_side, path_slot] at eq
      exact (E.outside _ _ _ hu ⟨_, strand_mem b j w, eq.symm⟩).elim
    · rw [path_slot, path_side] at eq
      exact (E.outside _ _ _ hw ⟨_, strand_mem b i u, eq⟩).elim
    · rw [path_slot, path_slot] at eq
      have e := E.embedding (strand_mem b i u) (strand_mem b j w) eq
      by_cases ne : i = j
      · subst j
        exact .inl ⟨rfl,congrArg slot (strand_injective b i e)⟩
      obtain ⟨l,r⟩ := (crossing_iff b ne _ _).mp e
      exact .inr ⟨ne,congrArg slot l,congrArg slot r⟩
  · rintro (⟨rfl,rfl⟩ | ⟨ne,rfl,rfl⟩)
    · rfl
    · rw [clock, path_slot, path_slot, (crossing_iff b ne _ _).mpr ⟨rfl,rfl⟩]

theorem path_injective (b : Bool) (i : Strand) : Function.Injective (E.path b i) := by
  intro s t eq
  exact ((E.path_eq_iff b i i s t).mp eq).elim And.right (fun h => (h.1 rfl).elim)

theorem meet_iff (b : Bool) {i j : Strand} (ne : i ≠ j) (s t : I) :
    E.path b i s = E.path b j t ↔ s = clock b i j ∧ t = clock b i j := by
  rw [path_eq_iff, or_iff_right (fun h => ne h.1), and_iff_right ne]

theorem path_intersection (b : Bool) {i j : Strand} (ne : i ≠ j) :
    range (E.path b i) ∩ range (E.path b j) = {J (strand b i (time b i j))} := by
  ext x
  constructor
  · rintro ⟨⟨s,rfl⟩,⟨t,eq⟩⟩
    rw [((E.meet_iff b ne s t).mp eq.symm).1, path_clock]
    rfl
  · rintro rfl
    have meet := (E.meet_iff b ne _ _).mpr ⟨rfl,rfl⟩
    exact ⟨⟨_,E.path_clock b i j⟩, ⟨_,meet.symm.trans (E.path_clock b i j)⟩⟩

theorem clock_interior (b : Bool) (i j : Strand) : clock b i j ∈ Ioo (0 : I) 1 := by
  have ht := time_interior b i j
  exact ⟨unitInterval.nonneg'.trans_lt (slot_strict ht.1),
    (slot_strict ht.2).trans_le unitInterval.le_one'⟩

theorem clock_flip (b : Bool) (i j k : Strand) :
    clock (!b) i j < clock (!b) i k ↔ clock b i k < clock b i j := by
  simp only [clock,slot_strict.lt_iff_lt,order_flip]

theorem clock_negated (b : Bool) {i j k : Strand} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    decide (clock (!b) i j < clock (!b) i k) = !decide (clock b i j < clock b i k) := by
  simp only [clock,slot_strict.lt_iff_lt]
  exact order_negated b ij ik jk

theorem no_triple (b : Bool) {i j k : Strand} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {s t u : I} (first : E.path b i s = E.path b j t) : E.path b i s ≠ E.path b k u :=
  fun second => time_ne b ij ik jk (slot_strict.injective (((E.meet_iff b ij s t).mp first).1.symm.trans
    ((E.meet_iff b ik s u).mp second).1))

/-- Any alteration is confined to the image of the open square. This
also fixes both ports, even if the chart is wild at its boundary. -/
theorem unchanged (b : Bool) (i : Strand) (t : I)
    (out : E.path b i t ∉ J '' Metric.ball 0 4) :
    E.path b i t = E.path (!b) i t := by
  rcases slot_cases t with ⟨s,u,_,rfl⟩ | ⟨u,rfl⟩
  · rw [path_side, path_side]
  rw [path_slot] at out
  rw [path_slot, path_slot]
  rcases (unitInterval.nonneg' (t := u)).eq_or_lt with h | h
  · rw [← h, show strand b i 0 = port (i,false) from endpoints b i false,
      show strand (!b) i 0 = port (i,false) from endpoints (!b) i false]
  rcases (unitInterval.le_one' (t := u)).eq_or_lt with e | e
  · rw [e, show strand b i 1 = port (i,true) from endpoints b i true,
      show strand (!b) i 1 = port (i,true) from endpoints (!b) i true]
  exact (out ⟨_,mem_ball_zero_iff.mpr (strand_interior b i ⟨h,e⟩),rfl⟩).elim

theorem exterior_fiber {K : Set X} (sep : Disjoint K (J '' Metric.ball 0 4))
    (b : Bool) (i : Strand) (t : I) {x : X} (hx : x ∈ K) :
    E.path b i t = x ↔ E.path (!b) i t = x := by
  constructor
  · intro eq
    exact (E.unchanged b i t (eq.symm ▸ Set.disjoint_left.mp sep hx)).symm.trans eq
  · intro eq
    have same := E.unchanged (!b) i t (eq.symm ▸ Set.disjoint_left.mp sep hx)
    rw [Bool.not_not] at same
    exact same.symm.trans eq

/-- An exterior meeting cannot move across either of the two internal
crossings. This is uniform in the choice of diagram and second strand. -/
theorem exterior_order {b : Bool} {i : Strand} {t : I}
    (out : E.path b i t ∉ J '' Metric.ball 0 4) :
    (∀ c j, t < clock c i j) ∨ (∀ c j, clock c i j < t) := by
  have left (h : t ≤ slot 0) (c : Bool) (j : Strand) : t < clock c i j :=
    h.trans_lt (slot_strict (time_interior c i j).1)
  have right (h : slot 1 ≤ t) (c : Bool) (j : Strand) : clock c i j < t :=
    (slot_strict (time_interior c i j).2).trans_le h
  rcases slot_cases t with ⟨s,u,hu,e⟩ | ⟨u,e⟩
  · have lt : (u : ℝ) < 1 := hu
    cases s
    · left
      apply left
      rw [e]
      change (u : ℝ)/2/2 ≤ (0+1)/2/2
      linarith
    · right
      apply right
      rw [e]
      change ((1:ℝ)+1)/2/2 ≤ ((1-u)+1)/2
      linarith
  subst t
  rcases (unitInterval.nonneg' (t := u)).eq_or_lt with h | h
  · exact .inl (left (congrArg slot h.symm).le)
  rcases (unitInterval.le_one' (t := u)).eq_or_lt with e | e
  · exact .inr (right (congrArg slot e.symm).le)
  exact (out ⟨_,mem_ball_zero_iff.mpr (strand_interior b i ⟨h,e⟩),(E.path_slot b i u).symm⟩).elim

theorem exterior_meeting {Y : Type*} (g : Y → X)
    (sep : Disjoint (range g) (J '' Metric.ball 0 4))
    (b : Bool) (i : Strand) (t : I) (y : Y) :
    (E.path b i t = g y ↔ E.path (!b) i t = g y) ∧
    (E.path b i t = g y →
      (∀ c j, t < clock c i j) ∨ (∀ c j, clock c i j < t)) := by
  refine ⟨E.exterior_fiber sep b i t (mem_range_self _), fun eq => ?_⟩
  exact E.exterior_order (b := b) (Set.disjoint_left.mp sep ⟨y,eq.symm⟩)

/-- The two full diagrams with parametrized arms fixed pointwise. -/
theorem glue (b : Bool) :
    (∀ i, Continuous (E.path b i) ∧ Function.Injective (E.path b i)) ∧
    (∀ i s t, E.path b i (sideSlot s t) = E.arm i s t) ∧
    (∀ i j, i ≠ j → ∀ s t, E.path b i s = E.path b j t ↔
      s = clock b i j ∧ t = clock b i j) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      decide (clock (!b) i j < clock (!b) i k) = !decide (clock b i j < clock b i k)) ∧
    ∀ i t, E.path b i t ∉ J '' Metric.ball 0 4 →
      E.path b i t = E.path (!b) i t ∧
      ((∀ c j, t < clock c i j) ∨ (∀ c j, clock c i j < t)) :=
  ⟨fun i => ⟨(E.path b i).continuous, E.path_injective b i⟩, E.path_side b,
    fun _ _ ne => E.meet_iff b ne, fun _ _ _ ij ik jk => clock_negated b ij ik jk,
    fun i t out => ⟨E.unchanged b i t out, E.exterior_order out⟩⟩

end Exterior
end
end Db666.R3.Template
