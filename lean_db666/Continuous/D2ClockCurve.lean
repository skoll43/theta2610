import D2ClockAngle
import D2BandTripod

/-!
# Parametrizing the boundary and marking its ports

The plane chart transports a full clockwise turn to the common frontier.
Every half-open interval of length 2π traverses the frontier exactly once.
The principal angles give distinct real coordinates to the actual ports.
-/

open Set Real

namespace Db666.D2Geometry.BandChart

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {D : PlanarDrawing P} {r : ℝ}

variable (A : BandChart D c r)

noncomputable def trace (t : ℝ) : S.Point := D.ψ.symm (A.H (onClock r t) : Sphere)

noncomputable def angle (x : BandPortAt D c r) : ℝ := clock (A.H.symm x.point)

theorem trace_continuous : Continuous A.trace :=
  D.ψ.symm.continuous.comp
    (OnePoint.continuous_coe.comp (A.H.continuous.comp (onClock_continuous r)))

theorem trace_add (a : ℝ) : A.trace (a + 2 * π) = A.trace a := by
  rw [trace, onClock_add, trace]

theorem trace_mod (a t : ℝ) : A.trace (toIcoMod two_pi_pos a t) = A.trace t := by
  have periodic : Function.Periodic A.trace (2 * π) := A.trace_add
  unfold toIcoMod
  exact periodic.sub_zsmul_eq _

theorem trace_inj (a : ℝ) : InjOn A.trace (Ico a (a + 2 * π)) := by
  intro x hx y hy eq
  have same := (A.trace_mod 0 x).trans (eq.trans (A.trace_mod 0 y).symm)
  have h := congrArg clock (A.H.injective (OnePoint.coe_injective (D.ψ.symm.injective same)))
  have principal (t : ℝ) : toIcoMod two_pi_pos 0 t ∈ Ico 0 (2 * π) := by
    simpa using toIcoMod_mem_Ico two_pi_pos 0 t
  rw [clock_onClock A.pos (principal x), clock_onClock A.pos (principal y)] at h
  have times := congrArg (toIcoMod two_pi_pos a) h
  rwa [toIcoMod_toIcoMod, toIcoMod_toIcoMod, (toIcoMod_eq_self _).mpr hx,
    (toIcoMod_eq_self _).mpr hy] at times

theorem trace_level (t : ℝ) : D.band c (A.trace t) = r := by
  rw [PlanarDrawing.band, Function.comp_apply, trace, D.ψ.apply_symm_apply, ← A.boundary,
    A.H.symm_apply_apply, onClock_norm A.pos]

theorem trace_cover (B : D.DirectBand c r) (a : ℝ) :
    frontier {p | r ≤ D.band c p} = A.trace '' Ico a (a + 2 * π) := by
  rw [B.adapted.disks.frontier_out]
  ext p
  constructor
  · intro hp
    have level : tubeHeight (range (D.spine c)) (D.ψ p) = r := hp
    obtain ⟨_, _, x, _, hx⟩ := (tubeHeight_le (isCompact_range (D.spine_continuous c))
      (range_nonempty _) B.adapted.width.2 _).mp level.le
    rw [hx] at level
    refine ⟨_, toIcoMod_mem_Ico two_pi_pos a (clock (A.H.symm x)), ?_⟩
    rw [A.trace_mod, trace, onClock_clock A.pos ((A.boundary x).mpr level),
      A.H.apply_symm_apply, ← hx, D.ψ.symm_apply_apply]
  · rintro ⟨t, _, rfl⟩
    exact A.trace_level t

theorem angle_range (x : BandPortAt D c r) : A.angle x ∈ Ico 0 (2 * π) := clock_range _

theorem trace_angle (x : BandPortAt D c r) : A.trace (A.angle x) = D.ψ.symm (x.point : Sphere) := by
  rw [trace, angle, onClock_clock A.pos ((A.boundary x.point).mpr x.level), A.H.apply_symm_apply]

theorem angle_inj (B : D.DirectBand c r) (exactArcs : ExactArcs T) :
    Function.Injective A.angle := by
  intro x y eq
  have same := congrArg A.trace eq
  rw [A.trace_angle, A.trace_angle] at same
  exact BandPortAt.point_injective B exactArcs (OnePoint.coe_injective (D.ψ.symm.injective same))

theorem angle_cw (x y z : BandPortAt D c r) :
    A.cw x.point y.point z.point ↔ (A.angle x < A.angle y ∧ A.angle y < A.angle z) ∨
      (A.angle y < A.angle z ∧ A.angle z < A.angle x) ∨
      (A.angle z < A.angle x ∧ A.angle x < A.angle y) := by
  have ne (w : BandPortAt D c r) : A.H.symm w.point ≠ 0 :=
    norm_pos_iff.mp (A.pos.trans_eq ((A.boundary w.point).mpr w.level).symm)
  exact cycle_clock (ne x) (ne y) (ne z)

end Db666.D2Geometry.BandChart
