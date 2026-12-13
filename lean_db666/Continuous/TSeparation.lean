import TJordan
import R3Boundary

/-! A single pair of regions for every row of a triangle graph. -/

open Set
open scoped unitInterval

namespace Db666.ThetaT

open D2Plane D2Geometry SphereReduction Theta2610Encoder R3

structure Regions (Γ L R : Set Plane) : Prop where
  ol : IsOpen L
  orr : IsOpen R
  disjoint : Disjoint L R
  cover : L ∪ R = Γᶜ
  left : frontier L = Γ
  right : frontier R = Γ

theorem regions (sf : RelativeSchoenflies) {U : Drawing} (A : Chart U) {t : Shape}
    (ht : t.Good) : ∃ L R, Regions (t.outline A) L R := by
  obtain ⟨γ,c,p,i,img⟩ := outline_jordan A ht
  have circle : Nonempty (UnitAddCircle ≃ₜ ↥(t.outline A)) := by
    rw [← img]
    exact circle_of_periodic γ c p i
  let e := circle.some.symm.trans rim_circle.some
  obtain ⟨F,h⟩ := sf circle rim_circle e
  have eq : F ⁻¹' rim = t.outline A := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx⟩ := e.surjective ⟨F z,hz⟩
      have same : F x = F z := (h x).trans (congrArg Subtype.val hx)
      exact F.injective same ▸ x.property
    · intro hz
      change F z ∈ rim
      rw [show F z = (e ⟨z,hz⟩).val from h ⟨z,hz⟩]
      exact (e ⟨z,hz⟩).property
  refine ⟨F ⁻¹' Metric.ball 0 1,F ⁻¹' (Metric.closedBall 0 1)ᶜ,
    Metric.isOpen_ball.preimage F.continuous,
    Metric.isClosed_closedBall.isOpen_compl.preimage F.continuous,?_,?_,?_,?_⟩
  · exact disjoint_left.mpr fun _ a b => b (Metric.ball_subset_closedBall a)
  · rw [← eq]
    ext z
    simp only [mem_union,mem_preimage,mem_compl_iff,Metric.mem_ball,Metric.mem_closedBall,
      rim,Metric.mem_sphere,not_le]
    exact (ne_iff_lt_or_gt).symm
  · rw [← F.preimage_frontier,frontier_ball _ one_ne_zero]
    exact eq
  · rw [← F.preimage_frontier,frontier_compl,frontier_closedBall _ one_ne_zero]
    exact eq

open scoped Classical in
noncomputable def paint (L : Set Plane) (p : Plane) : Bool := decide (p ∈ L)

theorem paint_iff {L : Set Plane} {p q : Plane} :
    paint L p = paint L q ↔ (p ∈ L ↔ q ∈ L) := by
  classical
  rw [Bool.eq_iff_iff]
  simp [paint]

theorem Regions.constant {Γ L R : Set Plane} (reg : Regions Γ L R) {f : I → Plane}
    (cf : Continuous f) {l r : I} (lr : l ≤ r) (off : ∀ x ∈ Icc l r, f x ∉ Γ) :
    paint L (f l) = paint L (f r) := by
  have conn := (isPreconnected_Icc (a := l) (b := r)).image f cf.continuousOn
  have sub : f '' Icc l r ⊆ L ∪ R := by
    rw [reg.cover]
    rintro _ ⟨x,hx,rfl⟩
    exact off x hx
  have left := mem_image_of_mem f (left_mem_Icc.mpr lr)
  have right := mem_image_of_mem f (right_mem_Icc.mpr lr)
  exact paint_iff.mpr ⟨fun h => conn.subset_left_of_subset_union reg.ol reg.orr
    reg.disjoint sub ⟨_,left,h⟩ right,fun h => conn.subset_left_of_subset_union reg.ol reg.orr
      reg.disjoint sub ⟨_,right,h⟩ left⟩

end Db666.ThetaT
