import D2PortCode
import D2PortLiterals

/-!
# Realization of every requested port

Each crossing of a residual edge with a cut arm has one port before and
one after its contact, in the order of the stored residual edge. Each
incidence at one of the three cut vertices has one terminal port.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence ContinuousCrossingOrder Theta2610Encoder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ} {C : CrossBlocks D}

structure PortCoverage (D : PlanarDrawing P) (c : Cut theta2610SimpleGraph) (r : ℝ) : Prop where
  crossing : ∀ e (X : BandCrossing c e) out,
    ∃! x : BandPortAt D c r, x.f = X.f ∧ x.Cross e out
  terminal : ∀ v f, (v = c.u ∨ v = c.v1 ∨ v = c.v2) →
    c.Residual f → Incident theta2610SimpleGraph f v →
    ∃! x : BandPortAt D c r, x.f = f ∧ x.Term v

private theorem same_event {e : Edge} {X Y : BandCrossing c e} (eq : X.f = Y.f) : X = Y := by
  cases X
  cases Y
  congr

theorem CrossBlocks.BandBanks.coverage (B : C.BandBanks c r) (exactArcs : ExactArcs T)
    (stars : D.BandStars c (thetaRotations T) r) : PortCoverage D c r := by
  have inj := BandPortAt.point_injective B.direct exactArcs
  constructor
  · intro e X out
    obtain ⟨a, b, piece, before, after, low, high, _⟩ :=
      B.signs X.f e X.residual X.arm X.crosses (bandForward c e)
    let z := if out then b else a
    have endpoint : X.Endpoint D r out z := ⟨a, b, piece, rfl⟩
    have level : D.band c (P.edgePath X.f z) = r := by
      unfold z
      split <;> assumption
    have path := (D.on_spine exactArcs c X.f (X.time P)).mp
      ⟨X.spineTime P, (X.center D).symm⟩
    let x : BandPortAt D c r :=
      ⟨X.f, X.time P, z, X.spineTime P,
        ⟨X.residual, level, path, X.endpoint_mem endpoint⟩, (X.center D).symm⟩
    have cross : x.Cross e out := by
      refine ⟨X.arm, X.crosses, rfl, ?_⟩
      change if out then X.time P < z else z < X.time P
      unfold z
      cases out
      · exact before
      · exact after
    refine ⟨x, ⟨rfl, cross⟩, ?_⟩
    rintro y ⟨edge, Y⟩
    have same : Y.event = X := same_event edge
    have other := Y.endpoint
    rw [same] at other
    apply inj
    change D.path y.f y.z = D.path X.f z
    rw [edge, X.endpoint_unique other endpoint]
  · intro v f vertex hf inc
    have path := (c.vertex_on_path T v).mpr vertex
    obtain ⟨z, exit, _⟩ := stars.unique v f path hf inc
    have contact : c.OnPath T (P.edgePath f (terminalTime theta2610SimpleGraph v f)) :=
      (terminal_pos P inc).symm ▸ path
    obtain ⟨i, hit⟩ := (D.on_spine exactArcs c f _).mpr contact
    obtain ⟨a, b, part, mem, level⟩ := exit
    let x : BandPortAt D c r := ⟨f, terminalTime theta2610SimpleGraph v f, z, i,
      ⟨hf, level, contact, a, b, part, mem⟩, hit⟩
    have term : x.Term v := ⟨inc, rfl, a, b, part, mem, level⟩
    exact ⟨x, ⟨rfl, term⟩, fun _ other => inj (other.2.point_eq term stars other.1)⟩

end Db666.D2Geometry
