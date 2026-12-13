import R3Template

/-!
# Straightening the three strands of the upper diagram

At each abscissa the vertical homeomorphism fixes heights outside
the interval [−2,2] and carries the roof to height one by linear
interpolation on either side. It fixes the entire central strip and
both diagonals, including the three crossings.
-/

open Set
open scoped unitInterval

namespace Db666.R3.Template

open D2Plane

noncomputable section

def OnLine (i : Strand) (z : Plane) : Prop :=
  match i with
  | .up => z.2 = z.1
  | .down => z.2 = -z.1
  | .middle => z.2 = 1

private def ramp (a b y : ℝ) : ℝ :=
  if y ≤ -2 then y else (y + 2) * ((b + 2) / (a + 2)) - 2

private def liftY (a b y : ℝ) : ℝ :=
  if y ≤ a then ramp a b y else -ramp (-a) (-b) (-y)

private theorem ramp_at {a : ℝ} (ha : -2 < a) (b : ℝ) : ramp a b a = b := by
  rw [ramp,ite_eq_right ha.not_ge]
  have h : a + 2 ≠ 0 := by linarith
  field_simp
  ring

private theorem ramp_le {a b y : ℝ} (ha : -2 < a) (hb : -2 < b) (h : y ≤ a) :
    ramp a b y ≤ b := by
  have pos : 0 < (b + 2)/(a + 2) := div_pos (by linarith) (by linarith)
  have eq := ramp_at ha b
  rw [ramp,ite_eq_right ha.not_ge] at eq
  rw [ramp]
  split
  · linarith
  · linarith [mul_le_mul_of_nonneg_right (add_le_add_left h (2 : ℝ)) pos.le]

private theorem ramp_inv {a b : ℝ} (ha : -2 < a) (hb : -2 < b) (y : ℝ) :
    ramp b a (ramp a b y) = y := by
  rcases le_or_gt y (-2) with h | h
  · simp [ramp,h]
  have pa : 0 < a + 2 := by linarith
  have pb : 0 < b + 2 := by linarith
  have lt : -2 < ramp a b y := by
    rw [ramp,ite_eq_right h.not_ge]
    linarith [mul_pos (show 0 < y + 2 by linarith) (div_pos pb pa)]
  rw [ramp,ite_eq_right lt.not_ge,ramp,ite_eq_right h.not_ge,sub_add_cancel]
  field_simp
  ring

private theorem liftY_right {a b y : ℝ} (ha : |a| < 2) (h : a ≤ y) :
    liftY a b y = -ramp (-a) (-b) (-y) := by
  rcases h.eq_or_lt with rfl | h
  · rw [liftY,ite_eq_left le_rfl,ramp_at (abs_lt.mp ha).1,
      ramp_at (show -2 < -a by linarith [(abs_lt.mp ha).2]),neg_neg]
  · exact ite_eq_right h.not_ge

private theorem liftY_inv {a b : ℝ} (ha : |a| < 2) (hb : |b| < 2) (y : ℝ) :
    liftY b a (liftY a b y) = y := by
  rcases le_total y a with h | h
  · have le := ramp_le (abs_lt.mp ha).1 (abs_lt.mp hb).1 h
    rw [liftY.eq_def a b y,ite_eq_left h,liftY,ite_eq_left le,ramp_inv (abs_lt.mp ha).1 (abs_lt.mp hb).1]
  · have na : -2 < -a := by linarith [(abs_lt.mp ha).2]
    have nb : -2 < -b := by linarith [(abs_lt.mp hb).2]
    have le := ramp_le na nb (neg_le_neg h)
    rw [liftY_right ha h,liftY_right hb (by linarith),neg_neg,ramp_inv na nb,neg_neg]

private theorem liftY_same {a : ℝ} (ha : |a| < 2) (y : ℝ) : liftY a a y = y := by
  have pos : a + 2 ≠ 0 := by linarith [(abs_lt.mp ha).1]
  have neg : -a + 2 ≠ 0 := by linarith [(abs_lt.mp ha).2]
  unfold liftY ramp
  split_ifs <;> simp [pos,neg]

private theorem liftY_far {a : ℝ} (ha : |a| < 2) (b : ℝ) {y : ℝ} (hy : 2 ≤ |y|) :
    liftY a b y = y := by
  obtain ⟨l,r⟩ := abs_lt.mp ha
  rcases le_abs.mp hy with h | h
  · rw [liftY_right ha (by linarith),ramp,ite_eq_left (by linarith),neg_neg]
  · rw [liftY,ite_eq_left (by linarith),ramp,ite_eq_left (by linarith)]

private theorem ramp_cont {a b y : Plane → ℝ} (ca : Continuous a) (cb : Continuous b)
    (cy : Continuous y) (ha : ∀ z, -2 < a z) :
    Continuous fun z => ramp (a z) (b z) (y z) := by
  have ratio : Continuous (fun z => (b z + 2) / (a z + 2)) := (cb.add continuous_const).div (ca.add continuous_const)
    (show ∀ z, a z + 2 ≠ 0 by intro z; linarith [ha z])
  refine cy.if_le (((cy.add (continuous_const (y := (2:ℝ)))).mul ratio).sub
    (continuous_const (y := (2:ℝ)))) cy (continuous_const (y := (-2:ℝ))) ?_
  intro z eq
  rw [eq]
  ring

private theorem liftY_cont {a b : Plane → ℝ} (ca : Continuous a) (cb : Continuous b)
    (ha : ∀ z, |a z| < 2) : Continuous fun z => liftY (a z) (b z) z.2 := by
  have neg (z : Plane) : -2 < -a z := by linarith [(abs_lt.mp (ha z)).2]
  refine Continuous.if_le (ramp_cont ca cb continuous_snd (fun z => (abs_lt.mp (ha z)).1))
    (ramp_cont ca.neg cb.neg continuous_snd.neg neg).neg continuous_snd ca ?_
  intro z h
  rw [h,ramp_at (abs_lt.mp (ha z)).1,ramp_at (neg z),neg_neg]

private theorem roof_small (x : ℝ) : |roof x| < 2 := by
  have lo : 0 ≤ roof x := le_min zero_le_one (le_max_left ..)
  have hi : roof x ≤ 1 := min_le_left ..
  rw [abs_of_nonneg lo]
  linarith

private theorem roof_cont : Continuous fun z : Plane => roof z.1 :=
  continuous_const.min (continuous_const.max (continuous_const.sub continuous_fst.abs))

def flatten : Plane ≃ₜ Plane where
  toFun z := (z.1, liftY (roof z.1) 1 z.2)
  invFun z := (z.1, liftY 1 (roof z.1) z.2)
  left_inv z := Prod.ext rfl (liftY_inv (roof_small z.1) (by norm_num) z.2)
  right_inv z := Prod.ext rfl (liftY_inv (by norm_num) (roof_small z.1) z.2)
  continuous_toFun := continuous_fst.prodMk
    (liftY_cont roof_cont continuous_const (fun z => roof_small z.1))
  continuous_invFun := continuous_fst.prodMk
    (liftY_cont continuous_const roof_cont (by intro; norm_num))

theorem flatten_fst (z : Plane) : (flatten z).1 = z.1 := rfl

theorem flatten_fixed {z : Plane} (h : |z.1| ≤ 2) : flatten z = z := by
  refine Prod.ext rfl ?_
  change liftY (roof z.1) 1 z.2 = z.2
  rw [central h,liftY_same (by norm_num)]

theorem flatten_far {z : Plane} (h : 2 ≤ |z.2|) : flatten z = z :=
  Prod.ext rfl (liftY_far (roof_small z.1) 1 h)

theorem flatten_diagonal {z : Plane} (h : z.2 = z.1 ∨ z.2 = -z.1) : flatten z = z := by
  rcases le_total |z.1| 2 with l | r
  · exact flatten_fixed l
  apply flatten_far
  rcases h with h | h <;> simpa [h] using r

theorem flatten_roof (x : ℝ) : flatten (x,roof x) = (x,1) := by
  refine Prod.ext rfl ?_
  change liftY (roof x) 1 (roof x) = 1
  rw [liftY,ite_eq_left le_rfl,ramp_at (abs_lt.mp (roof_small x)).1]

theorem flatten_line (i : Strand) (z : Plane) :
    OnLine i (flatten z) ↔ z.2 = height true i z.1 := by
  cases i
  · have eq := flatten_diagonal (z := (z.1,z.1)) (.inl rfl)
    constructor
    · intro h
      have e : flatten z = (z.1,z.1) := Prod.ext rfl h
      exact congrArg Prod.snd (flatten.injective (e.trans eq.symm))
    · intro h
      change (flatten z).2 = (flatten z).1
      rw [flatten_diagonal (.inl h)]
      exact h
  · have eq := flatten_diagonal (z := (z.1,-z.1)) (.inr rfl)
    constructor
    · intro h
      have e : flatten z = (z.1,-z.1) := Prod.ext rfl h
      exact congrArg Prod.snd (flatten.injective (e.trans eq.symm))
    · intro h
      change (flatten z).2 = -(flatten z).1
      rw [flatten_diagonal (.inr h)]
      exact h
  · change (flatten z).2 = 1 ↔ z.2 = phase true * roof z.1
    rw [show phase true = 1 from rfl, one_mul]
    constructor
    · intro h
      have e : flatten z = (z.1,1) := Prod.ext rfl h
      exact congrArg Prod.snd (flatten.injective (e.trans (flatten_roof z.1).symm))
    · intro h
      have e : z = (z.1,roof z.1) := Prod.ext rfl h
      rw [e,flatten_roof]

theorem flatten_iff (i : Strand) (z : Plane) (hz : z ∈ Metric.closedBall 0 4) :
    z ∈ range (strand true i) ↔ OnLine i (flatten z) := by
  rw [flatten_line]
  constructor
  · rintro ⟨t,rfl⟩
    rfl
  · intro hy
    rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hz
    have bounds := abs_le.mp hz.1
    let t : I := ⟨(z.1+4)/8, by constructor <;> linarith⟩
    have eq : abscissa t = z.1 := by
      simp only [abscissa,t]
      ring
    exact ⟨t,Prod.ext eq ((congrArg (height true i) eq).trans hy.symm)⟩

end
end Db666.R3.Template
