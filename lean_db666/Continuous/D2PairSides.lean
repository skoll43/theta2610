import D2PairCross
import D2ExteriorTurn
import D2DisjointTripods
import D2DisjointExterior

/-!
# D2-06. Signed intersection in the actual exterior disk

A bridge between disjoint chords produces two tripods with equal turn.
At a crossing we instead start at the unique intersection. Passing to
the exterior reverses cyclic order, which determines the sign of the
difference of the two boundary indicators.
-/

open Set Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {C : CrossBlocks D} {fn : Assign}
variable {mirror : Bool}

open D2Pair

variable {q d : ChordInput} {n m : ℕ} {L : ChordTable C r}

namespace MiddleChord

variable (M : MiddleChord D r q) (N : MiddleChord D r d)

theorem path_level (B : D.DirectBand q.c r) {p : Plane} (hp : p ∈ range M.path) :
    r ≤ tubeHeight (range (D.spine q.c)) p := by
  obtain ⟨t,rfl⟩ := hp
  rcases eq_or_ne t 0 with rfl | h₀
  · rw [M.path_start,M.left.level]
  rcases eq_or_ne t 1 with rfl | h₁
  · rw [M.path_end,M.right.level]
  exact (M.path_outside B ⟨unitInterval.pos_iff_ne_zero.mpr h₀,
    unitInterval.lt_one_iff_ne_one.mpr h₁⟩).le

theorem disjoint_sides (B : D.DirectBand q.c r) (same : q.c = d.c)
    (A : BandChart D q.c r) (disj : Disjoint (range M.path) (range N.path)) :
    A.cw M.left.point N.left.point M.right.point ↔
      A.cw M.left.point N.right.point M.right.point := by
  have B' : D.DirectBand d.c r := same ▸ B
  have nOpen (t : I) (ht : t ∈ Ioo (0 : I) 1) :
      r < tubeHeight (range (D.spine q.c)) (N.path t) := by
    rw [same]; exact N.path_outside B' ht
  obtain ⟨a,b,h₀,h₁,t₀,t₁,ea,eb,e₀,e₁,turn,sa,sb,s₀,s₁⟩ :=
    disjoint_tripods A.exterior_connected M.path_continuous N.path_continuous (M.path_injective B)
      (fun _ ht => M.path_outside B ht) nOpen
      (by simp [M.path_start,M.left.level]) (by simp [M.path_end,M.right.level]) disj
  rw [M.path_start] at ea
  rw [M.path_end] at eb
  rw [N.path_start] at e₀
  rw [N.path_end] at e₁
  have ext {p : Plane} (hp : p ∈ {x : Plane | r < tubeHeight (range (D.spine q.c)) x} ∪ range N.path) :
      r ≤ tubeHeight (range (D.spine q.c)) p := by
    rcases hp with h | h
    · exact le_of_lt h
    · rw [same]; exact N.path_level B' h
  have common {h : I → Plane} (tr : Tripod a b h)
      (sub : range h ⊆ {x : Plane | r < tubeHeight (range (D.spine q.c)) x} ∪ range N.path)
      (endpt : tubeHeight (range (D.spine d.c)) (h 1) = r) :
      0 < tr.turn ↔ A.cw M.left.point (h 1) M.right.point := by
    rw [← ea,← eb]
    exact A.exterior_turn tr (fun t => M.path_level B (sa (mem_range_self t)))
      (fun t => M.path_level B (sb (mem_range_self t))) (fun t => ext (sub (mem_range_self t)))
      (by rw [ea,M.left.level]) (by rw [eb,M.right.level]) (by rw [same]; exact endpt)
  rw [← e₀,← e₁,← common t₀ s₀ (by rw [e₀,N.left.level]),
    ← common t₁ s₁ (by rw [e₁,N.right.level]),turn]

theorem crossing_sides (B : D.DirectBand q.c r) (ex : ExactArcs T) (same : q.c = d.c)
    (ind : theta2610SimpleGraph.mustCross q.f d.f = true)
    (A : BandChart D q.c r) (C : CrossBlocks D) {s t : I} (eq : M.path s = N.path t) (b : Bool) :
    A.cw M.left.point (if b then N.right.point else N.left.point) M.right.point ↔
      sign (decide (M.left.z < M.right.z)) * sign (decide (N.left.z < N.right.z)) *
        sign (C.frames.sign q.f d.f) ≠ sign b := by
  obtain ⟨a,localTurn⟩ := M.cross_turn N B ex same ind C eq b
  have B' : D.DirectBand d.c r := same ▸ B
  have ne := (MeetInput.ofChord q d same ind).edge_ne
  have four := M.four_ports N B ex same ne
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at four
  have level : tubeHeight (range (D.spine q.c)) (N.half t b 1) = r := by
    rw [same]
    cases b
    · rw [N.half_left,N.left.level]
    · rw [N.half_right,N.right.level]
  have read := A.exterior_turn a (M.half_exterior B _ _)
    (by rw [same]; exact N.half_exterior B' _ _) (M.half_exterior B _ _)
    (by rw [M.half_left,M.left.level]) level (by rw [M.half_right,M.right.level])
  rw [M.half_left,M.half_right] at read
  have endpt : N.half t b 1 = if b then N.right.point else N.left.point := by
    cases b
    · exact N.half_left _
    · exact N.half_right _
  rw [← endpt,Ne,← localTurn,read]
  refine ⟨fun h => A.cw_asymm h,fun h => ?_⟩
  exact (A.cw_trichotomy M.left.level M.right.level level (by tauto)
    (by rw [endpt]; split <;> tauto) (by rw [endpt]; split <;> exact Ne.symm (by tauto))).resolve_left h

end MiddleChord
end Db666.D2Geometry
