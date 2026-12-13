import D2ChordPath
import D2FacingPorts
import D2ChordGates

/-!
Concrete checks for D2-02. On the parameter interval take the distance to
the nearer of two contacts. At radius 1/8 there are four level points.
Only the two inner ones bound the chord, in either labelling of the contacts.
-/

open Set
open scoped unitInterval

namespace Db666.CheckD2ChordGeometry

open D2Geometry

noncomputable section

def a : I := ⟨1/8, by norm_num⟩
def x : I := ⟨1/4, by norm_num⟩
def b : I := ⟨3/8, by norm_num⟩
def l : I := ⟨5/8, by norm_num⟩
def y : I := ⟨3/4, by norm_num⟩
def d : I := ⟨7/8, by norm_num⟩

def height (t : I) : ℝ := min |(t : ℝ) - 1/4| |(t : ℝ) - 3/4|

theorem height_continuous : Continuous height := by
  unfold height
  fun_prop

theorem ordered : 0 < a ∧ a < x ∧ x < b ∧ b < l ∧ l < y ∧ y < d ∧ d < 1 := by
  change (0 : ℝ) < 1/8 ∧ (1 : ℝ)/8 < 1/4 ∧ (1 : ℝ)/4 < 3/8 ∧ (3 : ℝ)/8 < 5/8 ∧
    (5 : ℝ)/8 < 3/4 ∧ (3 : ℝ)/4 < 7/8 ∧ (7 : ℝ)/8 < 1
  norm_num

theorem sublevel (t : I) : height t ≤ 1/8 ↔ t ∈ Icc a b ∪ Icc l d := by
  rw [height, min_le_iff, abs_le, abs_le]
  change _ ↔ (1/8 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3/8) ∨ (5/8 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 7/8)
  norm_num [le_sub_iff_add_le, sub_le_iff_le_add]

theorem below (t : I) : height t < 1/8 ↔ t ∈ Ioo a b ∪ Ioo l d := by
  rw [height, min_lt_iff, abs_lt, abs_lt]
  change _ ↔ (1/8 < (t : ℝ) ∧ (t : ℝ) < 3/8) ∨ (5/8 < (t : ℝ) ∧ (t : ℝ) < 7/8)
  norm_num [lt_sub_iff_add_lt, sub_lt_iff_lt_add]

theorem four_ports (t : I) : height t = 1/8 ↔ t = a ∨ t = b ∨ t = l ∨ t = d := by
  obtain ⟨_, ax, xb, bl, ly, yd, _⟩ := ordered
  rw [le_antisymm_iff, sublevel, ← not_lt, below]
  simp only [mem_union, mem_Icc, mem_Ioo]
  grind

theorem two : Two height (1/8) x y a b l d := by
  obtain ⟨oa, ax, xb, bl, ly, yd, de⟩ := ordered
  have ha := (four_ports a).mpr (.inl rfl)
  have hb := (four_ports b).mpr (.inr (.inl rfl))
  have hl := (four_ports l).mpr (.inr (.inr (.inl rfl)))
  have hd := (four_ports d).mpr (.inr (.inr (.inr rfl)))
  refine ⟨⟨ax.le, xb.le, fun _ => ⟨oa, ax, ha⟩, fun _ => ⟨xb, ?_, hb⟩,
      fun t ht => (sublevel t).mpr (.inl ht), ?_⟩,
    ⟨ly.le, yd.le, fun _ => ⟨?_, ly, hl⟩, fun _ => ⟨yd, de, hd⟩,
      fun t ht => (sublevel t).mpr (.inr ht), ?_⟩,
    sublevel, .inl ⟨bl, hb, hl, ?_⟩⟩
  · exact bl.trans (ly.trans (yd.trans de))
  · rintro t ⟨_, tb⟩
    rw [four_ports]
    grind
  · exact oa.trans (ax.trans (xb.trans bl))
  · rintro t ⟨lt, _⟩
    rw [four_ports]
    grind
  · rintro t ⟨bt, tl⟩
    rw [← not_le, sublevel]
    exact fun h => h.elim (fun k => bt.not_ge k.2) (fun k => tl.not_ge k.1)

theorem inner_only (t : I) :
    height t = 1/8 ∧ BetweenContacts x t y ↔ t = b ∨ t = l := by
  obtain ⟨_, ax, xb, bl, ly, yd, _⟩ := ordered
  rw [four_ports, BetweenContacts]
  grind

/-- The two applications of uniqueness use opposite orders of the contacts. -/
theorem selected : facing x y a b = b ∧ facing y x l d = l := by
  obtain ⟨_, ax, xb, _, ly, yd, _⟩ := ordered
  obtain ⟨hb, midb⟩ := (inner_only b).mpr (.inl rfl)
  obtain ⟨hl, midl⟩ := (inner_only l).mpr (.inr rfl)
  exact ⟨(two.facing_unique (right_mem_Icc.mpr (ax.trans xb).le) hb midb).symm,
    (two.swap.facing_unique (left_mem_Icc.mpr (ly.trans yd).le) hl (Or.symm midl)).symm⟩

def forward := chordTime (facing x y a b) (facing y x l d)
def backward := chordTime (facing y x l d) (facing x y a b)

theorem orientation :
    forward 0 = b ∧ forward 1 = l ∧ StrictMono forward ∧ range forward = Icc b l ∧
    backward 0 = l ∧ backward 1 = b ∧ StrictAnti backward ∧ range backward = Icc b l := by
  obtain ⟨_, _, xb, bl, ly, _, _⟩ := ordered
  have lt := two.facing_lt.mpr (xb.trans (bl.trans ly))
  refine ⟨?_, ?_, (chordTime_mono _ _).mpr lt, ?_, ?_, ?_, (chordTime_anti _ _).mpr lt, ?_⟩
  all_goals simp [forward, backward, selected.1, selected.2, chordTime_range,
    uIcc_of_le bl.le, uIcc_of_ge bl.le]

private theorem proper : ProperChord (Subtype.val : I → ℝ) (Icc (3/8) (5/8)) b l := by
  have bl : b < l := ordered.2.2.2.1
  have le : (3 : ℝ)/8 ≤ 5/8 := bl.le
  apply proper_chord continuous_subtype_val Subtype.val_injective isClosed_Icc bl
  · rw [frontier_Icc le]
    exact .inl rfl
  · rw [frontier_Icc le]
    exact .inr rfl
  · rw [interior_Icc]
    exact fun _ h => h

theorem both_proper :
    ProperChord ((Subtype.val : I → ℝ) ∘ forward) (Icc (3/8) (5/8)) 0 1 ∧
    ProperChord ((Subtype.val : I → ℝ) ∘ backward) (Icc (3/8) (5/8)) 0 1 :=
  ⟨chordTime_proper continuous_subtype_val Subtype.val_injective
      (two.facing_proper (.inl proper)),
    chordTime_proper continuous_subtype_val Subtype.val_injective
      (two.swap.facing_proper (.inr proper))⟩

end

private def s₁ : Lit := ⟨1, true⟩
private def s₂ : Lit := ⟨2, false⟩
private def ord : Lit := ⟨3, true⟩
private def z₁ : Lit := ⟨4, true⟩
private def z₂ : Lit := ⟨5, true⟩
private def values : Assign := fun i => decide (i = 3 ∨ i = 4)

/-- The second input is negative. The two XORs output true and false,
and the second output is read negatively. Flipping it violates the CNF. -/
theorem mid_gate :
    (chordCNF .mid s₁ s₂ ord z₁ z₂).eval values = true ∧
    (chordBits .mid s₁ s₂ ord z₁ z₂).eval values = ⟨some true, some true, true⟩ ∧
    (chordCNF .mid s₁ s₂ ord z₁ z₂.neg).eval values = false :=
  ⟨rfl, (chordCNF_iff .mid s₁ s₂ ord z₁ z₂ values).mp rfl, rfl⟩

theorem corner_gate (dir : Bool) :
    chordCNF (.v1v2 dir) s₁ s₂ ord z₁ z₂ = [] ∧
    (chordBits (.v1v2 dir) s₁ s₂ ord z₁ z₂).eval values = ⟨none, none, dir⟩ :=
  ⟨rfl, rfl⟩

#print axioms two
#print axioms inner_only
#print axioms orientation
#print axioms both_proper
#print axioms mid_gate
#print axioms corner_gate

end Db666.CheckD2ChordGeometry
