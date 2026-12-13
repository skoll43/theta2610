import D2PortTour
import D2PortCoverage
import D2SlotCycle

/-!
# Agreement on the whole frontier

Each seam avoids every original edge. Clockwise betweenness is strict,
so the same formula covers coincident queries. It can be read using the
ambient chart, a real parameter along the common frontier or a finite
slot number based at stretch six.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {x y z : BandPortAt D c r} {C : CrossBlocks D} {fn : Assign}

namespace BandChart

variable {A : BandChart D c r} {w : ℕ → ℝ} {u : BandPortAt D c r → ℝ}

theorem Tour.no_seam (tour : A.Tour w u fn) (i : Fin 8) (f : Edge) :
    ¬ OnEdge T f (A.trace (w i.val)) := by
  intro hit
  have seam : A.trace (w 8) = A.trace (w 0) := by rw [tour.period,A.trace_add]
  have inj : InjOn A.trace (Ico (w 0) (w 8)) := by rw [tour.period]; exact A.trace_inj _
  have boundary : A.trace (w i.val) ∈ frontier {p | r ≤ D.band c p} := by
    rw [tour.eight.cover]
    exact mem_iUnion.mpr ⟨i,(eight_arc_seam tour.seams seam inj i i).mpr (.inl rfl)⟩
  obtain ⟨a,eq,_⟩ := (tour.covered _ boundary).mp ⟨f,hit⟩
  rw [tour.mark] at eq
  have idx (j : Fin 8) (hj : j = i ∨ j + 1 = i) : j = (a.key fn).slot := by
    apply (tour.only a j).mp
    rw [eq]
    exact (eight_arc_seam tour.seams seam inj i j).mpr hj
  have back := idx (i-1) (.inr (sub_add_cancel i 1))
  rw [← idx i (.inl rfl)] at back
  have impossible := sub_add_cancel i (1 : Fin 8)
  rw [back] at impossible
  exact one_ne_zero (add_left_cancel (impossible.trans (add_zero i).symm))

theorem cw_all (A : BandChart D c r) (B : D.DirectBand c r) (exactArcs : ExactArcs T)
    (stars : D.BandStars c (thetaRotations T) r) (keep : Agrees 1939 C.bandPrimary fn)
    (tour : A.Tour w u fn) (x y z : BandPortAt D c r) :
    A.cw x.point y.point z.point ↔ (x.key fn).cw (y.key fn) (z.key fn) := by
  by_cases xy : x = y
  · subst y
    rw [A.angle_cw,tour.cyclic]
    grind
  by_cases yz : y = z
  · subst z
    rw [A.angle_cw,tour.cyclic]
    grind
  by_cases zx : z = x
  · subst x
    rw [A.angle_cw,tour.cyclic]
    grind
  exact A.encoder_cw B exactArcs stars keep x y z xy yz zx

def SameOrder (A : BandChart D c r) (u : BandPortAt D c r → ℝ)
    (p : BandPortAt D c r → Fin 144) : Prop :=
  Function.Injective p ∧ ∀ x y z,
    (A.cw x.point y.point z.point ↔ cwStrictBetween 144 (p x).val (p y).val (p z).val = true) ∧
    (cwStrictBetween 144 (p x).val (p y).val (p z).val = true ↔
      (u x < u y ∧ u y < u z) ∨ (u y < u z ∧ u z < u x) ∨ (u z < u x ∧ u x < u y))

theorem Tour.same_order (tour : A.Tour w u fn) (B : D.DirectBand c r)
    (exactArcs : ExactArcs T) (stars : D.BandStars c (thetaRotations T) r)
    (keep : Agrees 1939 C.bandPrimary fn) {p : BandPortAt D c r → Fin 144}
    (pad : ∀ x : BandPortAt D c r, (x.key fn).padded (p x))
    (order : ∀ x y : BandPortAt D c r, (x.key fn).slot = (y.key fn).slot →
      ((x.key fn).lt (y.key fn) ↔ p x < p y)) :
    A.SameOrder u p := by
  have valid (x : BandPortAt D c r) := x.key_valid fn
  refine ⟨PortKey.padded_inj pad valid order (BandPortAt.key_injective B exactArcs stars C fn),?_⟩
  intro x y z
  have finite := PortKey.padded_cw pad valid order x y z
  exact ⟨(A.cw_all B exactArcs stars keep tour x y z).trans finite,
    finite.symm.trans (tour.cyclic x y z)⟩

end BandChart
end Db666.D2Geometry
