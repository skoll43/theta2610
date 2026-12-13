import D2RadialCuts
import D2RadialPiece

/-!
# Intersections after radial replacement

An inner point of a radial segment determines its centre by separation
of the marked balls. Away from that centre it also determines the unique
exit on the sphere. The original open gap containing this exit identifies
the edge, the side of the cut and then the original parameter.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry.ArcSystem

open D2Plane

variable {E : Type} {A : ArcSystem E} {r : ℝ}
variable {i j : A.Gap} {c : A.RadialCut i r} {d : A.RadialCut j r} {t u : I}

private structure Spoke (c : A.RadialCut i r) (t : I) where
  p : Plane
  node : A.Node p
  v : I
  inside : v ∈ Ioo i.a i.b
  side : (v = c.l ∧ t ∈ Icc i.a c.l) ∨ (v = c.rgt ∧ t ∈ Icc c.rgt i.b)
  rim : dist (A.f i.e v) p = r
  s : ℝ
  scale : s ∈ Ico 0 1
  point : c.path t = p + s • (A.f i.e v - p)
  zero : s = 0 → A.f i.e t = p

private theorem split_path (c : A.RadialCut i r) (ht : t ∈ Icc i.a i.b) :
    Nonempty (Spoke c t) ∨ t ∈ Icc c.l c.rgt := by
  rcases lt_or_ge t c.l with lt | le
  · obtain ⟨s, hs, act, zero⟩ := c.head ⟨ht.1, lt⟩
    exact .inl ⟨⟨_, ⟨i.e, i.a, i.seq.1, rfl⟩, c.l, ⟨c.al, c.lr.trans c.rb⟩,
      .inl ⟨rfl, ht.1, lt.le⟩, c.left, s, hs, act, fun h => congrArg _ (zero.mp h)⟩⟩
  rcases le_or_gt t c.rgt with h | h
  · exact .inr ⟨le, h⟩
  obtain ⟨s, hs, act, zero⟩ := c.tail ⟨h, ht.2⟩
  exact .inl ⟨⟨_, ⟨i.e, i.b, i.seq.2.1, rfl⟩, c.rgt, ⟨c.al.trans c.lr, c.rb⟩,
    .inr ⟨rfl, h.le, ht.2⟩, c.right, s, hs, act, fun h => congrArg _ (zero.mp h)⟩⟩

private theorem Spoke.distance (x : Spoke c t) : dist (c.path t) x.p = x.s * r := by
  rw [x.point, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg x.scale.1,
    ← dist_eq_norm, x.rim]

private theorem Spoke.near (x : Spoke c t) (hr : 0 < r) : dist (c.path t) x.p < r := by
  rw [x.distance]
  exact mul_lt_of_lt_one_left hr x.scale.2

private theorem Spoke.off_middle (x : Spoke c t) (hr : 0 < r) (hu : u ∈ Icc d.l d.rgt) :
    c.path t ≠ d.path u := by
  intro eq
  have low := x.near hr
  rw [eq, d.middle hu] at low
  exact low.not_ge (d.outside _ x.node u hu)

private theorem Spoke.meet (x : Spoke c t) (y : Spoke d u) (hr : 0 < r)
    (sep : ∀ p, A.Node p → ∀ q, A.Node q → p ≠ q → r + r < dist p q)
    (same : i = j → HEq c d) (eq : c.path t = d.path u) : A.f i.e t = A.f j.e u := by
  have center : x.p = y.p := by
    by_contra ne
    have triangle := dist_triangle x.p (c.path t) y.p
    rw [dist_comm x.p (c.path t), eq] at triangle
    have near := x.near hr
    rw [eq] at near
    exact (sep _ x.node _ y.node ne).not_ge
      (triangle.trans (add_le_add near.le (y.near hr).le))
  have factor : x.s = y.s := by
    apply mul_right_cancel₀ hr.ne'
    rw [← x.distance, ← y.distance, center, eq]
  by_cases zero : x.s = 0
  · exact (x.zero zero).trans (center.trans (y.zero (factor.symm.trans zero)).symm)
  have exit : A.f i.e x.v = A.f j.e y.v := by
    have hit := eq
    rw [x.point, y.point, ← center, ← factor] at hit
    exact sub_left_inj.mp ((smul_right_inj zero).mp (add_left_cancel hit))
  have gap : i = j := by
    by_contra ne
    exact i.excludes x.inside (exit.symm ▸ i.other ne (Ioo_subset_Icc_self y.inside))
  subst j
  obtain rfl := eq_of_heq (same rfl)
  apply congrArg (A.f i.e)
  have v := A.inj i.e exit
  rcases x.side with ⟨a, left⟩ | ⟨a, right⟩ <;>
    rcases y.side with ⟨b, left'⟩ | ⟨b, right'⟩
  · exact c.inj_head hr left left' eq
  · exact (c.lr.ne (a.symm.trans (v.trans b))).elim
  · exact (c.lr.ne' (a.symm.trans (v.trans b))).elim
  · exact c.inj_tail hr right right' eq

private theorem fixed_of_other (c : A.RadialCut i r) (ne : i ≠ j)
    (ht : t ∈ Icc i.a i.b) (hu : u ∈ Icc j.a j.b)
    (eq : A.f i.e t = A.f j.e u) : c.path t = A.f i.e t := by
  rcases i.end_or_open ht with rfl | rfl | inside
  · exact c.start
  · exact c.finish
  · exact (i.excludes inside (eq.symm ▸ i.other ne hu)).elim

theorem radial_meet (hr : 0 < r)
    (sep : ∀ p, A.Node p → ∀ q, A.Node q → p ≠ q → r + r < dist p q)
    (i j : A.Gap) (c : A.RadialCut i r) (d : A.RadialCut j r) (same : i = j → HEq c d)
    (t u : I) (ht : t ∈ Icc i.a i.b) (hu : u ∈ Icc j.a j.b) :
    c.path t = d.path u ↔ A.f i.e t = A.f j.e u := by
  constructor
  · intro eq
    rcases split_path c ht with ⟨⟨x⟩⟩ | a <;> rcases split_path d hu with ⟨⟨y⟩⟩ | b
    · exact x.meet y hr sep same eq
    · exact (x.off_middle hr b eq).elim
    · exact (y.off_middle hr a eq.symm).elim
    · rwa [c.middle a, d.middle b] at eq
  · intro eq
    by_cases ne : i ≠ j
    · rw [fixed_of_other c ne ht hu eq, fixed_of_other d ne.symm hu ht eq.symm, eq]
    obtain rfl := not_ne_iff.mp ne
    obtain rfl := eq_of_heq (same rfl)
    exact congrArg c.path (A.inj _ eq)

end Db666.D2Geometry.ArcSystem
