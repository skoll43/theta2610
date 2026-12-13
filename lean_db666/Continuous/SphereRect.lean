import SphereCells
import SphereParity

/-!
# Parity rectangles on the boundary of the cut along edge zero

The two strict arc tests share the comparison of the ends of the first
chord. It cancels in their parity, leaving the four comparisons between
different rows. Each crossing contributes exactly its activation bit.
-/

namespace Db666.D2Geometry.PoleParity

open KCompare Theta2610Encoder ContinuousCrossingOrder
open scoped Classical

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {r : ℝ}

private theorem realize_row (B : D.KAdapted (0 : Edge) r) {x z : Label} (hx : row x z) :
    ∃ L : KChord D (0 : Edge) r, L.first.label = x ∧ L.last.label = z := by
  obtain ⟨a, ha, _⟩ := B.realize_label hx.1
  obtain ⟨b, hb, _⟩ := B.realize_label hx.2.1
  have v : a.v = b.v :=
    (congrArg Prod.snd ha).trans (hx.2.2.1.trans (congrArg Prod.snd hb).symm)
  have ne : a.f ≠ b.f := fun eq =>
    hx.2.2.2 ((congrArg Prod.fst ha).symm.trans (eq.trans (congrArg Prod.fst hb)))
  exact ⟨⟨a, b, v, ne⟩, ha, hb⟩

private theorem arc_compare (x y z : Fin 72) (xz : x ≠ z) (zy : z ≠ y) (yx : y ≠ x) :
    cwStrictBetween 72 x.val y.val z.val =
      ((decide (x < z) != decide (z < y)) != !decide (x < y)) := by
  rw [KPortOrder.cwStrictBetween_xor x y z xz zy yx]
  have rev : decide (y.val < x.val) = !decide (x.val < y.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  rw [rev]
  rfl

private theorem cancel (xy xw zy zw a b c d u : Bool)
    (par : ((a ^^ b) ^^ (c ^^ d)) = (((u != zy) != !xy) ^^ ((u != zw) != !xw))) :
    (((xy ^^ a) ^^ (xw ^^ b)) ^^ ((zy ^^ c) ^^ (zw ^^ d))) = false := by
  revert par
  revert xy xw zy zw a b c d u
  decide

variable (L N : KChord D (0 : Edge) r) (C : CrossBlocks D)

private theorem hit_eq (i j : Bool) :
    decide (L.active N C.bandPrimary (i,j)) =
      hit (P.toCrossingPattern C.frames.sign C.frames.antisymm)
        (L.pick i).label (N.pick j).label := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, hit, Bool.and_eq_true, and_assoc]
  rfl

private theorem rect_of_parity (ori : (extractTheta2610PoleBits T).1 = false)
    (v : L.first.v ≠ N.first.v)
    (par : ((decide (L.active N C.bandPrimary (true,true)) ^^
        decide (L.active N C.bandPrimary (true,false))) ^^
      (decide (L.active N C.bandPrimary (false,true)) ^^
        decide (L.active N C.bandPrimary (false,false)))) =
      (L.indicator N C false ^^ L.indicator N C true)) :
    rect (P.toCrossingPattern C.frames.sign C.frames.antisymm)
      L.first.label L.last.label N.first.label N.last.label = false := by
  have arc (b : Bool) := arc_compare (L.first.code C).slot ((N.pick (!b)).code C).slot
    (L.last.code C).slot (KChord.slot_ne C L.ends_ne)
    (KChord.slot_ne C (L.ports_ne N v false (!b)))
    (KChord.slot_ne C (L.ports_ne N v true (!b)).symm)
  simp only [hit_eq, KChord.indicator, arc] at par
  simp only [KPortAt.code, ori] at par
  exact cancel _ _ _ _ _ _ _ _ _ par

/-- A row can have either orientation. Its two labels need only be
distinct incidences at the same exterior vertex. -/
theorem rect_zero {x z y w : Label} (ex : ExactArcs T) {r : ℝ}
    (B : D.KAdapted (0 : Edge) r) (poles : D.FirstPole) (C : CrossBlocks D)
    (ori : (extractTheta2610PoleBits T).1 = false)
    (hx : row x z) (hy : row y w) (v : x.2 ≠ y.2) :
    rect (P.toCrossingPattern C.frames.sign C.frames.antisymm) x z y w = false := by
  obtain ⟨L, a, b⟩ := realize_row B hx
  obtain ⟨N, c, d⟩ := realize_row B hy
  have ne : L.first.v ≠ N.first.v :=
    fun eq => v ((congrArg Prod.snd a).symm.trans (eq.trans (congrArg Prod.snd c)))
  rw [← a, ← b, ← c, ← d]
  exact rect_of_parity L N C ori ne (L.first_parity N ex ne B poles C)

end Db666.D2Geometry.PoleParity
