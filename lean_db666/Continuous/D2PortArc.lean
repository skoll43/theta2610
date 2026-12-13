import D2ClockCurve
import D2Unwrap
import D2SlotCuts
import D2PortKey

/-!
# Eight boundary arcs with marked ports

Read one period of the clockwise curve starting in the gap before the
least key. Place all seven internal cuts between slots. No port lies on
a seam, including the seam where the two ends of the period agree.
-/

open Set Real

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {D : PlanarDrawing P} {r : ℝ}

/-- The marks and all eight closed arcs are on the original sphere.
The lifted parameters give the linear order from the first seam. -/
def MarkedBoundary (A : BandChart D c r) (k : BandPortAt D c r → PortKey) : Prop :=
  ∃ (w : ℕ → ℝ) (u : BandPortAt D c r → ℝ),
    StrictMonoOn w (Iic 8) ∧ w 8 = w 0 + 2 * π ∧
    Eight {p | D.band c p ≤ r} {p | r ≤ D.band c p}
      (fun i => A.trace '' Icc (w i.val) (w (i.val + 1))) (fun i => A.trace (w i.val)) ∧
    (∀ x, A.trace (u x) = D.ψ.symm (x.point : Sphere) ∧
      u x ∈ Ioo (w (k x).slot.val) (w ((k x).slot.val + 1)) ∧
      ∀ j : Fin 8, D.ψ.symm (x.point : Sphere) ∈ A.trace '' Icc (w j.val) (w (j.val + 1)) ↔
        j = (k x).slot) ∧
    (∀ x y, (k x).lt (k y) ↔ u x < u y)

theorem BandChart.marked (A : BandChart D c r) (B : D.DirectBand c r)
    (exactArcs : ExactArcs T) (k : BandPortAt D c r → PortKey)
    (valid : ∀ x, (k x).Valid) (inj : Function.Injective k)
    (cw : ∀ x y z : BandPortAt D c r, x ≠ y → y ≠ z → z ≠ x →
      (A.cw x.point y.point z.point ↔ (k x).cw (k y) (k z))) :
    MarkedBoundary A k := by
  let _ := B.finite_ports exactArcs
  obtain ⟨a, u, inside, lift, order⟩ := unwrap_keys two_pi_pos inj
    (A.angle_inj B exactArcs) A.angle_range
    (fun x y z xy yz zx => (cw x y z xy yz zx).symm.trans (A.angle_cw x y z))
  have coord (x) : A.trace (u x) = D.ψ.symm (x.point : Sphere) := by
    rcases lift x with eq | eq
    · rw [eq, A.trace_angle]
    · rw [eq, A.trace_add, A.trace_angle]
  obtain ⟨w, inc, start, stop, marks⟩ := slot_cuts (u := u) (s := fun x => (k x).slot)
    (lt_add_of_pos_right a two_pi_pos) inside
    (fun x y lt => (order x y).mp (PortKey.slot_lt (valid x) (valid y) lt))
  have period : w 8 = w 0 + 2 * π := by rw [start, stop]
  have seam : A.trace (w 8) = A.trace (w 0) := by rw [period, A.trace_add]
  have unique : InjOn A.trace (Ico (w 0) (w 8)) := by rw [period]; exact A.trace_inj _
  refine ⟨w, u, inc, period, ?_, ?_, order⟩
  · obtain ⟨_, disks⟩ := B.boundary
    apply eight_arcs inc A.trace_continuous seam unique disks.complement disks.common
    rw [period, A.trace_cover B (w 0)]
  · intro x
    refine ⟨coord x, marks x, fun j => ?_⟩
    rw [← coord x]
    exact eight_arc_only inc seam unique (k x).slot (u x) (marks x) j

end Db666.D2Geometry
