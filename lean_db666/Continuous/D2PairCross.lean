import D2PairCrossRays
import D2PairPaths

/-!
# D2-06. Two tripods at a crossing of oriented middle chords

The outer arms run from the crossing to the start and end of the
first chord. The middle arm runs to one or the other endpoint of
the second. A clockwise turn reads a negative signed crossing at the
start of the second chord and a positive one at its end.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane ContinuousCrossingOrder

private theorem interior_endpoint {s : I} (hs : s ∈ Ioo (0 : I) 1) (b : Bool) :
    s ≠ (if b then 1 else 0) := by
  cases b
  · exact hs.1.ne'
  · exact hs.2.ne

/-- Split two curves at their only common point. No direction or
linearity hypothesis is needed here. -/
theorem split_tripod {f g : I → Plane} {s t : I}
    (cf : Continuous f) (cg : Continuous g) (inj : Function.Injective f)
    (hs : s ∈ Ioo (0 : I) 1) (ht : t ∈ Ioo (0 : I) 1) (hit : f s = g t)
    (only : ∀ x y, f x = g y → x = s ∧ y = t) (b : Bool) :
    Tripod (f ∘ chordTime s 0) (g ∘ chordTime t (if b then 1 else 0))
      (f ∘ chordTime s 1) := by
  have back := (chordTime_anti s 0).mpr hs.1
  have next := (chordTime_mono s 1).mpr hs.2
  have branch := chordTime_injective (interior_endpoint ht b)
  refine ⟨cf.comp (chordTime_continuous _ _), cg.comp (chordTime_continuous _ _),
    cf.comp (chordTime_continuous _ _), ⟨by simp [hit], ?_⟩, ⟨by simp [hit], ?_⟩,
      ⟨by simp, ?_⟩⟩
  · intro x y eq
    obtain ⟨u, v⟩ := only _ _ eq
    exact ⟨back.injective (u.trans (chordTime_zero _ _).symm),
      branch (v.trans (chordTime_zero _ _).symm)⟩
  · intro x y eq
    obtain ⟨u, v⟩ := only _ _ eq.symm
    exact ⟨branch (v.trans (chordTime_zero _ _).symm),
      next.injective (u.trans (chordTime_zero _ _).symm)⟩
  · intro x y eq
    have same : chordTime s 1 x = chordTime s 0 y := inj eq
    have lo : s ≤ chordTime s 1 x :=
      (chordTime_zero _ _).symm.le.trans (next.monotone unitInterval.nonneg')
    have hi : chordTime s 0 y ≤ s :=
      (back.antitone unitInterval.nonneg').trans (chordTime_zero _ _).le
    have u := le_antisymm (same.le.trans hi) lo
    exact ⟨next.injective (u.trans (chordTime_zero _ _).symm),
      back.injective (same.symm.trans (u.trans (chordTime_zero _ _).symm))⟩

namespace MiddleChord

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} {D : PlanarDrawing P} {r : ℝ}
variable {q d : ChordInput} (M : MiddleChord D r q) (N : MiddleChord D r d)

noncomputable def half (s : I) (b : Bool) : I → Plane :=
  M.path ∘ chordTime s (if b then 1 else 0)

theorem half_start (s : I) (b : Bool) : M.half s b 0 = M.path s := by
  simp [half]

theorem half_left (s : I) : M.half s false 1 = M.left.point := by
  simp [half, M.path_start]

theorem half_right (s : I) : M.half s true 1 = M.right.point := by
  simp [half, M.path_end]

theorem half_mem (s : I) (b : Bool) (v : I) : M.half s b v ∈ range M.path :=
  ⟨_, rfl⟩

theorem half_exterior (B : D.DirectBand q.c r) (s : I) (b : Bool) (v : I) :
    r ≤ tubeHeight (range (D.spine q.c)) (M.half s b v) := by
  obtain ⟨u, eq⟩ := M.half_mem s b v
  rw [← eq]
  rcases unitInterval.nonneg' (t := u) |>.eq_or_lt with start | pos
  · rw [← start, M.path_start, M.left.level]
  rcases unitInterval.le_one' (t := u) |>.eq_or_lt with last | lt
  · rw [last, M.path_end, M.right.level]
  exact (M.path_outside B ⟨pos, lt⟩).le

theorem half_injective (B : D.DirectBand q.c r) {s : I} (hs : s ∈ Ioo (0 : I) 1)
    (b : Bool) : Function.Injective (M.half s b) :=
  (M.path_injective B).comp (chordTime_injective (interior_endpoint hs b))

theorem half_toward (B : D.DirectBand q.c r) (C : CrossBlocks D)
    {e : Fin theta2610SimpleGraph.numEdges} (ind : theta2610SimpleGraph.mustCross q.f e = true)
    {s : I} (hs : s ∈ Ioo (0 : I) 1)
    (start : chordTime M.left.z M.right.z s = P.crossingParameter q.f e ind)
    (b : Bool) : StartsToward (M.half s b) 0 1
      (orientRay b (orientRay (decide (M.left.z < M.right.z)) (C.frames.ray q.f e))) := by
  let time := chordTime M.left.z M.right.z ∘ chordTime s (if b then 1 else 0)
  have ct : Continuous time :=
    (chordTime_continuous _ _).comp (chordTime_continuous _ _)
  have origin : time 0 = P.crossingParameter q.f e ind := by simpa [time] using start
  have back := (chordTime_anti s 0).mpr hs.1
  have next := (chordTime_mono s 1).mpr hs.2
  rcases lt_or_gt_of_ne (M.faces.order B q.off).2 with lt | gt
  · have inc := (chordTime_mono _ _).mpr lt
    rw [decide_eq_true lt]
    cases b
    · exact C.ray_toward ind ct origin false (inc.comp_strictAnti back)
    · exact C.ray_toward ind ct origin true (inc.comp next)
  · have dec := (chordTime_anti _ _).mpr gt
    rw [decide_eq_false gt.not_gt]
    cases b
    · simp only [orientRay, Bool.false_eq_true, ↓reduceIte, neg_neg]
      exact C.ray_toward ind ct origin true (dec.comp back)
    · exact C.ray_toward ind ct origin false (dec.comp_strictMono next)

theorem cross_turn (B : D.DirectBand q.c r) (ex : ExactArcs T)
    (same : q.c = d.c) (ind : theta2610SimpleGraph.mustCross q.f d.f = true)
    (C : CrossBlocks D) {s t : I} (hit : M.path s = N.path t) (b : Bool) :
    ∃ a : Tripod (M.half s false) (N.half t b) (M.half s true),
      0 < a.turn ↔ D2Pair.sign (decide (M.left.z < M.right.z)) *
        D2Pair.sign (decide (N.left.z < N.right.z)) * D2Pair.sign (C.frames.sign q.f d.f) =
          D2Pair.sign b := by
  have B' : D.DirectBand d.c r := same ▸ B
  obtain ⟨hs, ht, left, right⟩ := M.path_parameters N B ex same ind hit
  have only (x y : I) (eq : M.path x = N.path y) : x = s ∧ y = t := by
    obtain ⟨_, _, u, v⟩ := M.path_parameters N B ex same ind eq
    exact ⟨chordTime_injective (M.faces.order B q.off).2 (u.trans left.symm),
      chordTime_injective (N.faces.order B' d.off).2 (v.trans right.symm)⟩
  have a : Tripod (M.half s false) (N.half t b) (M.half s true) :=
    split_tripod M.path_continuous N.path_continuous (M.path_injective B) hs ht hit only b
  have rev := (theta2610SimpleGraph.mustCross_symm d.f q.f).trans ind
  refine ⟨a, ?_⟩
  rw [a.germ_turn (M.half_toward B C ind hs left false)
    (N.half_toward B' C rev ht right b) (M.half_toward B C ind hs left true)]
  exact C.cycle_sign ind _ _ b

end MiddleChord
end Db666.D2Geometry
