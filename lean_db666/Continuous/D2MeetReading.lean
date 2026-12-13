import D2MeetOrder
import D2OpenChord
import D2MeetCache

/-!
# D2-03. A returned literal tests the open chord

The two stored contacts may occur in either order. The crossing with g
lies outside both closed contact intervals, so strict betweenness of the
contacts is equivalent to membership in the actual open chord of f.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {C : CrossBlocks D} {fn : Assign}

namespace MeetInput

variable (p : MeetInput) (M : MiddleChord D r p.q)

theorem by_time (B : D.DirectBand p.q.c r) (keep : Agrees 1939 C.bandPrimary fn) :
    p.value fn = meetsBy p.q.mode (decide (M.left.t < p.time P))
      (decide (p.time P < M.left.t)) (decide (M.right.t < p.time P))
      (decide (p.time P < M.right.t)) := by
  unfold value
  cases h : p.q.mode with
  | v1v2 _ => rfl
  | v1Tail => exact (p.second_eval M B keep (.inl h)).2
  | v1Head => exact (p.second_eval M B keep (.inr (.inl h))).1
  | v2Head => exact (p.first_eval M B keep (.inl h)).1
  | v2Tail => exact (p.first_eval M B keep (.inr (.inl h))).2
  | mid =>
    rw [(p.first_eval M B keep (.inr (.inr h))).1,
      (p.second_eval M B keep (.inr (.inr h))).1]
    rfl

theorem between (B : D.DirectBand p.q.c r) (keep : Agrees 1939 C.bandPrimary fn) :
    p.value fn = true ↔ BetweenContacts M.left.t (p.time P) M.right.t := by
  obtain ⟨_,_,_,_,_,code,_⟩ := M.faces.intervals B p.q.off
  obtain ⟨hx,hy⟩ := p.distinct M B
  rw [p.by_time M B keep]
  exact code.meets_iff (p.interior P) hx hy

theorem value_iff (B : D.DirectBand p.q.c r) (keep : Agrees 1939 C.bandPrimary fn) :
    p.value fn = true ↔ p.point P ∈ M.openArc :=
  (p.between M B keep).trans (M.between_iff B (p.outside B))

/-- The same test applies to any witness of intersection of the two
edges in the representative, since the intersection is unique. -/
theorem point_iff (B : D.DirectBand p.q.c r) (keep : Agrees 1939 C.bandPrimary fn)
    {z : S.Point} (hz : OnEdge T p.q.f z ∧ OnEdge T p.g z) :
    p.value fn = true ↔ z ∈ M.openArc := by
  rw [(p.unique P z).mp hz]
  exact p.value_iff M B keep

theorem literal_iff (B : D.DirectBand p.q.c r) (keep : Agrees 1939 C.bandPrimary fn) (n : ℕ) :
    (p.cnf n).eval fn = true ↔ ((p.bit n).eval fn = true ↔ p.point P ∈ M.openArc) := by
  rw [p.cnf_iff,← p.value_iff M B keep]
  exact Bool.eq_iff_iff

theorem cached_iff (B : D.DirectBand p.q.c r) (keep : Agrees 1939 C.bandPrimary fn)
    {cache : MeetCache} (h : MeetCache.Good p.q.c fn cache) (n : ℕ) :
    (MeetCache.step cache p n).cnf.eval fn = true ↔
      ((MeetCache.step cache p n).out.eval fn = true ↔ p.point P ∈ M.openArc) := by
  rw [MeetCache.step_iff h rfl,← p.value_iff M B keep]
  exact Bool.eq_iff_iff

end MeetInput
end Db666.D2Geometry
