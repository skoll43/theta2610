import KIdentity

/-!
# Reading a band around the first edge using only the first pole

Edge 0 joins vertex 0 to vertex 2. Two ports can meet at the tail,
where the order of edges 2 and 8 is fixed by the first pole. Only edge
1 can meet the head. No comparison at vertex 1 enters this reading.
-/

open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane D2Incidence ContinuousCrossingOrder Theta2610Encoder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {r : ℝ}

def PlanarDrawing.FirstPole (D : PlanarDrawing P) : Prop :=
  PoleOrder (extractTheta2610PoleBits T).1
    (D.thetaChord 0 0) (D.thetaChord 0 2) (D.thetaChord 0 8)

variable {x y z : KPortAt D (0 : Edge) r}

namespace KPortAt

private theorem at_first_tail (h : x.i = 0) : x.f = (2 : Edge) ∨ x.f = (8 : Edge) := by
  have choices : ∀ f : Edge, f ≠ 0 → KCompare.touches f 0 = true → f = 2 ∨ f = 8 := by
    decide
  exact choices x.f x.ne ((KCompare.touches_iff x.f 0).mpr ((P.kTime_zero_iff x.ne.symm).mp h))

private theorem at_first_head (h : x.i = 1) : x.f = (1 : Edge) := by
  have only : ∀ f : Edge, f ≠ 0 → KCompare.touches f 2 = true → f = 1 := by decide
  exact only x.f x.ne ((KCompare.touches_iff x.f 2).mpr ((P.kTime_one_iff x.ne.symm).mp h))

private theorem first_head_unique (C : CrossBlocks D) (h : x.i = 1) (k : y.i = 1) : x = y := by
  apply key_injective C
  simp only [key, h, k, one_ne_zero, ↓reduceIte, at_first_head h, at_first_head k]

private theorem first_tail_rank (C : CrossBlocks D) (poles : D.FirstPole)
    (h : x.i = 0) (k : y.i = 0) :
    CycleCW (D.chord (KCompare.tail 0) (0 : Edge)) (D.chord (KCompare.tail 0) x.f)
      (D.chord (KCompare.tail 0) y.f) ↔ (x.key C).rank < (y.key C).rank := by
  simp only [key, h, k, ↓reduceIte]
  change CycleCW (D.thetaChord 0 0) (D.thetaChord 0 x.f) (D.thetaChord 0 y.f) ↔
    (KCompare.corner (extractTheta2610PoleBits T).1 0 0).idxOf x.f <
      (KCompare.corner (extractTheta2610PoleBits T).1 0 0).idxOf y.f
  unfold PlanarDrawing.FirstPole at poles
  generalize (extractTheta2610PoleBits T).1 = m at poles ⊢
  rcases at_first_tail h with hx | hx <;> rcases at_first_tail k with hy | hy <;> rw [hx, hy]
  · exact iff_of_false (fun a => a.asymm a) (lt_irrefl _)
  · cases m
    · exact iff_of_false (CycleCW.asymm poles) (by decide)
    · exact iff_of_true poles (by decide)
  · cases m
    · exact iff_of_true poles (by decide)
    · exact iff_of_false (CycleCW.asymm poles) (by decide)
  · exact iff_of_false (fun a => a.asymm a) (lt_irrefl _)

end KPortAt

namespace KChart

open KPortAt

variable (A : KChart D (0 : Edge) r) (B : D.KAdapted (0 : Edge) r)
    (ex : ExactArcs T) (poles : D.FirstPole) (C : CrossBlocks D)

include A B ex poles C

private theorem first_sorted (a : x.i ≤ y.i) (b : y.i ≤ z.i)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    A.cw x.point y.point z.point ↔ (x.key C).cw (y.key C) (z.key C) := by
  have inj := KPortAt.point_injective B.sep ex
  have read {p q w : Plane} := A.median (p := p) (q := q) (w := w)
    B.pieces B.sep ex a b (inj.ne xy) (inj.ne yz) (inj.ne zx)
  have hi : y.i < 1 := unitInterval.le_one'.lt_of_ne fun h =>
    yz (first_head_unique C h (le_antisymm unitInterval.le_one' (h ▸ b)))
  rcases (show 0 ≤ y.i from unitInterval.nonneg').eq_or_lt with h | lo
  · have hx := le_antisymm (a.trans h.ge) unitInterval.nonneg'
    have same := hx.trans h
    have lt := b.lt_of_ne fun eq => no_three C same eq xy yz zx
    have dh := z.from_spine lt.ne (d := D.chord (KCompare.tail 0) (0 : Edge))
      (by rw [← h]; exact axis_tail D 0 (h.trans_lt lt))
    rw [PortKey.cw_first_tie (z := z.key C) (show (x.key C).time = (y.key C).time from same) lt,
      read (x.same_start same.symm (x.tail_toward hx)) (y.self_start (y.tail_toward h.symm)) dh,
      cycle_turn, first_tail_rank C poles hx h.symm]
    simp [KPortAt.key, hx, h.symm]
  have mid := And.intro lo hi
  rcases a.eq_or_lt with eq | lt
  · have gt := b.lt_of_ne fun bad => no_three C eq bad xy yz zx
    have mx : 0 < x.i ∧ x.i < 1 := eq.symm ▸ mid
    obtain ⟨opp, ray⟩ := x.opposite y C mx eq xy
    rw [PortKey.cw_first_tie (z := z.key C) (show (x.key C).time = (y.key C).time from eq) gt,
      read (x.same_start eq.symm (x.depart C mx)) (y.self_start (y.depart C mid))
        (z.from_spine gt.ne (y.forward C mid gt)),
      ray, cancel_left, y.cycle_iff C mid, x.key_side C mx, y.key_side C mid, opp]
    cases y.sideBank C <;> simp
  have from_left {w : Plane} := read (w := w) (x.from_spine lt.ne' (y.backward C mid lt))
    (y.self_start (y.depart C mid))
  rcases b.eq_or_lt with eq | gt
  · have mz : 0 < z.i ∧ z.i < 1 := eq ▸ mid
    obtain ⟨opp, ray⟩ := z.opposite y C mz eq.symm yz.symm
    rw [PortKey.cw_second_tie (z := z.key C) (show (x.key C).time < (y.key C).time from lt) eq,
      from_left (z.same_start eq (z.depart C mz)), ray, cancel_right, y.cycle_iff C mid,
      y.key_side C mid, z.key_side C mz, opp]
    cases y.sideBank C <;> simp
  rw [PortKey.cw_strict (z := z.key C) (show (x.key C).time < (y.key C).time from lt) gt,
    from_left (z.from_spine gt.ne (y.forward C mid gt)), y.key_side C mid, y.cycle_iff C mid]

theorem first_slots (x y z : KPortAt D (0 : Edge) r) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    A.cw x.point y.point z.point ↔
      cwStrictBetween 72 (x.code C).slot.val (y.code C).slot.val (z.code C).slot.val = true := by
  refine Iff.trans ?_ (x.key_cw_iff y z C)
  let matchesOrder (p q w : KPortAt D (0 : Edge) r) :=
    A.cw p.point q.point w.point ↔ (p.key C).cw (q.key C) (w.key C)
  have rot {p q w} (h : matchesOrder p q w) : matchesOrder q w p :=
    ⟨fun cw => PortKey.cw_rotate (h.mp (A.cw_rotate (A.cw_rotate cw))),
      fun cw => A.cw_rotate (h.mpr (PortKey.cw_rotate (PortKey.cw_rotate cw)))⟩
  have rev (h : matchesOrder x z y) : matchesOrder x y z := by
    have pts := KPortAt.point_injective B.sep ex
    have keys := KPortAt.key_injective (e := (0 : Edge)) (r := r) C
    exact ⟨fun cw => (PortKey.cw_total (keys.ne xy) (keys.ne yz) (keys.ne zx)).resolve_right
      (fun bad => A.cw_asymm cw (h.mpr bad)),
      fun cw => (A.cw_trichotomy x.level y.level z.level (pts.ne xy) (pts.ne yz)
        (pts.ne zx)).resolve_right (fun bad => PortKey.cw_asymm cw (h.mp bad))⟩
  rcases le_total x.i y.i with a | a
  · rcases le_total y.i z.i with b | b
    · exact A.first_sorted B ex poles C a b xy yz zx
    rcases le_total x.i z.i with c | c
    · exact rev (A.first_sorted B ex poles C c b zx.symm yz.symm xy.symm)
    · exact rot (A.first_sorted B ex poles C c a zx xy yz)
  · rcases le_total z.i y.i with b | b
    · exact rev (rot (rot (A.first_sorted B ex poles C b a yz.symm xy.symm zx.symm)))
    rcases le_total z.i x.i with c | c
    · exact rot (rot (A.first_sorted B ex poles C b c yz zx xy))
    · exact rev (rot (A.first_sorted B ex poles C a c xy.symm zx.symm yz.symm))

end KChart

end Db666.D2Geometry
