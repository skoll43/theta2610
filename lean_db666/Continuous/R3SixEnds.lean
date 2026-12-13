import R3Collar
import R3PatchTimes

/-!
# Six exterior tails of a triangular face

Cut each selected edge at the first and last visits to the larger
closed square. The visits enclose both crossings. The six remaining
tails are disjoint even at their ports. There is no restriction on
excursions of the original edge between these visits.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid}

theorem Triple.Valid.cross (ht : t.Valid) {i j : Strand} (ne : i ≠ j) :
    Cross (label t i) (label t j) := by
  obtain ⟨_, _, ab, ac, bc⟩ := ht
  have rev : ∀ {x y : Edge}, Cross x y → Cross y x :=
    fun {x y} h => (theta2610SimpleGraph.mustCross_symm y x).trans h
  cases i <;> cases j <;> first
    | exact (ne rfl).elim
    | exact ab
    | exact ac
    | exact bc
    | exact rev ab
    | exact rev ac
    | exact rev bc

theorem Square.cross_level (S : Square A ht) {i j : Strand} (ne : i ≠ j) :
    ‖S.F (A.path (label t i)
      ((Concrete.parameters U).crossingParameter _ _ (ht.cross ne)))‖ = 1 := by
  apply (S.boundary _).mpr
  cases i <;> cases j <;> try exact (ne rfl).elim
  · exact .inl (.inl ⟨_, left_mem_uIcc, rfl⟩)
  · exact .inl (.inl ⟨_, right_mem_uIcc, rfl⟩)
  · exact .inl (.inr ⟨_, left_mem_uIcc, rfl⟩)
  · exact .inl (.inr ⟨_, right_mem_uIcc, rfl⟩)
  · exact .inr ⟨_, left_mem_uIcc, rfl⟩
  · exact .inr ⟨_, right_mem_uIcc, rfl⟩

structure SixEnds (S : Square A ht) (r : ℝ) where
  lo : Strand → I
  hi : Strand → I
  rad : 1 < r
  left : ∀ i, 0 < lo i
  right : ∀ i, hi i < 1
  ordered : ∀ i, lo i < hi i
  left_level : ∀ i, ‖S.F (A.path (label t i) (lo i))‖ = r
  right_level : ∀ i, ‖S.F (A.path (label t i) (hi i))‖ = r
  first : ∀ i s, s < lo i → r < ‖S.F (A.path (label t i) s)‖
  last : ∀ i s, hi i < s → r < ‖S.F (A.path (label t i) s)‖

private theorem first_last {f : I → ℝ} {r : ℝ} (cf : Continuous f)
    (left : r < f 0) (right : r < f 1) (visit : ∃ z, f z < r) :
    ∃ l h : I, 0 < l ∧ h < 1 ∧ l < h ∧ f l = r ∧ f h = r ∧
      (∀ s, s < l → r < f s) ∧ (∀ s, h < s → r < f s) := by
  obtain ⟨z,hz⟩ := visit
  have closed : IsClosed {s | f s ≤ r} := isClosed_le cf continuous_const
  obtain ⟨l, low⟩ := closed.isCompact.exists_isLeast ⟨z, hz.le⟩
  obtain ⟨h, high⟩ := closed.isCompact.exists_isGreatest ⟨z, hz.le⟩
  have fl : f l = r := by
    obtain ⟨a,ha,eq⟩ := intermediate_value_Icc' (show (0 : I) ≤ l from bot_le)
      cf.continuousOn (show r ∈ Icc (f l) (f 0) from ⟨low.1, left.le⟩)
    exact (congrArg f (le_antisymm (low.2 eq.le) ha.2)).trans eq
  have fh : f h = r := by
    obtain ⟨a,ha,eq⟩ := intermediate_value_Icc (show h ≤ (1 : I) from le_top)
      cf.continuousOn (show r ∈ Icc (f h) (f 1) from ⟨high.1, right.le⟩)
    exact (congrArg f (le_antisymm ha.1 (high.2 eq.le))).trans eq
  have lz : l < z := (low.2 hz.le).lt_of_ne (fun e => hz.ne (e ▸ fl))
  exact ⟨l,h,unitInterval.pos_iff_ne_zero.mpr (fun e => left.ne' (e ▸ fl)),
    unitInterval.lt_one_iff_ne_one.mpr (fun e => right.ne' (e ▸ fh)),
    lz.trans_le (high.2 hz.le),fl,fh,
    fun _ lt => lt_of_not_ge fun le => lt.not_ge (low.2 le),
    fun _ lt => lt_of_not_ge fun le => lt.not_ge (high.2 le)⟩

theorem Square.sixEnds (S : Square A ht) {r : ℝ} (hr : 1 < r)
    (ends : ∀ e : Edge, ∀ s : I, s = 0 ∨ s = 1 → r < ‖S.F (A.path e s)‖) :
    Nonempty (SixEnds S r) := by
  have visit (i : Strand) : ∃ z, ‖S.F (A.path (label t i) z)‖ < r := by
    have other : ∃ j : Strand, i ≠ j := by
      cases i
      · exact ⟨.down, by decide⟩
      · exact ⟨.middle, by decide⟩
      · exact ⟨.up, by decide⟩
    obtain ⟨j,ne⟩ := other
    exact ⟨_,(S.cross_level ne).trans_lt hr⟩
  choose lo hi h using fun i => first_last (S.F.continuous.comp (A.continuous (label t i))).norm
    (ends _ _ (.inl rfl)) (ends _ _ (.inr rfl)) (visit i)
  exact ⟨⟨lo,hi,hr,fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2.1,
    fun i => (h i).2.2.2.1,fun i => (h i).2.2.2.2.1,
    fun i => (h i).2.2.2.2.2.1,fun i => (h i).2.2.2.2.2.2⟩⟩

namespace SixEnds

variable {S : Square A ht} {r : ℝ} (T : SixEnds S r)

theorem between (i j : Strand) (ne : i ≠ j) :
    (Concrete.parameters U).crossingParameter _ _ (ht.cross ne) ∈ Ioo (T.lo i) (T.hi i) := by
  have low := (S.cross_level ne).trans_lt T.rad
  constructor
  · rcases lt_trichotomy (T.lo i) _ with lt | eq | gt
    · exact lt
    · exact (low.ne (eq ▸ T.left_level i)).elim
    · exact (low.not_ge (T.first i _ gt).le).elim
  · rcases lt_trichotomy _ (T.hi i) with lt | eq | gt
    · exact lt
    · exact (low.ne (eq.symm ▸ T.right_level i)).elim
    · exact (low.not_ge (T.last i _ gt).le).elim

def cut (i : Strand) (s : Bool) : I := if s then T.hi i else T.lo i

theorem at_cut (i : Strand) (s : Bool) :
    ‖S.F (A.path (label t i) (T.cut i s))‖ = r := by
  cases s
  · exact T.left_level i
  · exact T.right_level i

theorem turn_interior (i : Strand) (s : Bool) : T.cut i s ∈ Ioo (0 : I) 1 := by
  cases s
  · exact ⟨T.left i, (T.ordered i).trans (T.right i)⟩
  · exact ⟨(T.left i).trans (T.ordered i), T.right i⟩

noncomputable def armTime (i : Strand) (s : Bool) : I → I :=
  chordTime (if s then 1 else 0) (T.cut i s)

noncomputable def arm (i : Strand) (s : Bool) : I → Plane :=
  A.path (label t i) ∘ T.armTime i s

noncomputable def port (p : Strand × Bool) : Plane := T.arm p.1 p.2 1

theorem continuous (i : Strand) (s : Bool) : Continuous (T.arm i s) :=
  (A.continuous _).comp (chordTime_continuous ..)

theorem arm_zero (i : Strand) (s : Bool) :
    T.arm i s 0 = A.path (label t i) (if s then 1 else 0) := by
  rw [arm, Function.comp_apply, armTime, chordTime_zero]

theorem arm_one (i : Strand) (s : Bool) :
    T.arm i s 1 = A.path (label t i) (T.cut i s) := by
  rw [arm, Function.comp_apply, armTime, chordTime_one]

theorem port_level (p : Strand × Bool) : ‖S.F (T.port p)‖ = r := by
  rw [port, T.arm_one, T.at_cut]

theorem arm_left (i : Strand) {z : I} (hz : z < 1) : T.armTime i false z < T.lo i :=
  ((chordTime_mono 0 (T.lo i)).mpr (T.left i) hz).trans_eq (chordTime_one ..)

theorem arm_right (i : Strand) {z : I} (hz : z < 1) : T.hi i < T.armTime i true z :=
  (chordTime_one 1 (T.hi i)).symm.trans_lt ((chordTime_anti 1 (T.hi i)).mpr (T.right i) hz)

theorem outside (i : Strand) (s : Bool) (z : I) (hz : z < 1) :
    r < ‖S.F (T.arm i s z)‖ := by
  cases s
  · exact T.first i _ (T.arm_left i hz)
  · exact T.last i _ (T.arm_right i hz)

theorem level_le (i : Strand) (s : Bool) (z : I) : r ≤ ‖S.F (T.arm i s z)‖ := by
  rcases (unitInterval.le_one' (t := z)).eq_or_lt with rfl | lt
  · exact (T.port_level (i,s)).symm.le
  · exact (T.outside i s z lt).le

theorem armTime_injective (i : Strand) (s : Bool) : Function.Injective (T.armTime i s) := by
  cases s
  · exact chordTime_injective (T.left i).ne
  · exact chordTime_injective (T.right i).ne'

theorem time_lt (i : Strand) (z w : I) : T.armTime i false z < T.armTime i true w := by
  have a : T.armTime i false z ≤ T.lo i := by
    rcases (unitInterval.le_one' (t := z)).eq_or_lt with rfl | lt
    · exact (chordTime_one 0 (T.lo i)).le
    · exact (T.arm_left i lt).le
  have b : T.hi i ≤ T.armTime i true w := by
    rcases (unitInterval.le_one' (t := w)).eq_or_lt with rfl | lt
    · exact (chordTime_one 1 (T.hi i)).symm.le
    · exact (T.arm_right i lt).le
  exact a.trans_lt ((T.ordered i).trans_le b)

/-- Tails avoid even the full paths of the other two selected edges. -/
theorem avoids {i j : Strand} (ne : i ≠ j) (s : Bool) (z : I) :
    T.arm i s z ∉ range (A.path (label t j)) := by
  rintro ⟨u, hit⟩
  have cross := Patch.time_from_meet A (ht.cross ne)
    (s := T.armTime i s z) (u := u) hit.symm
  have level := S.cross_level ne
  rw [cross] at level
  exact T.rad.not_ge ((T.level_le i s z).trans_eq level)

theorem separate (i : Strand) (s : Bool) (z : I) (j : Strand) (q : Bool) (w : I)
    (eq : T.arm i s z = T.arm j q w) : i = j ∧ s = q ∧ z = w := by
  have same : i = j := by_contra fun ne => T.avoids ne s z ⟨_,eq.symm⟩
  subst j
  have times : T.armTime i s z = T.armTime i q w := A.injective _ eq
  have side : s = q := by
    cases s <;> cases q
    · rfl
    · exact ((T.time_lt i z w).ne times).elim
    · exact ((T.time_lt i w z).ne' times).elim
    · rfl
  subst q
  exact ⟨rfl, rfl, T.armTime_injective i s times⟩

theorem port_injective : Function.Injective T.port := by
  rintro ⟨i,s⟩ ⟨j,q⟩ eq
  obtain ⟨a,b,_⟩ := T.separate i s 1 j q 1 eq
  exact Prod.ext a b

theorem disjoint {p q : Strand × Bool} (ne : p ≠ q) :
    Disjoint (range (T.arm p.1 p.2)) (range (T.arm q.1 q.2)) := by
  rw [disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w,eq⟩
  obtain ⟨a,b,_⟩ := T.separate _ _ z _ _ w eq.symm
  exact ne (Prod.ext a b)

end SixEnds
end Db666.R3
