import K13Exterior

/-!
# Signed intersection with a segment of a residual edge

The exterior point at either end can be a port or a vertex. Distinct
stored edges meeting in the chord give a transverse crossing strictly
outside the closed band. Its sign uses the two actual time orientations.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry.MiddleChord

open D2Plane D2Incidence ContinuousCrossingOrder Theta2610Encoder D2Pair

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {r : ℝ} {q : ChordInput}
variable (M : MiddleChord D r q) (B : D.DirectBand q.c r) (A : BandChart D q.c r)
variable {g : Edge} {x y : I}

open scoped Classical in
noncomputable def sideBit (z : Plane) : Bool := decide (M.side A z)

open scoped Classical in
@[simp] theorem sideBit_iff (z : Plane) : M.sideBit A z = true ↔ M.side A z :=
  decide_eq_true_iff

include B in
theorem sideBit_boundary {z : Plane} (level : tubeHeight (range (D.spine q.c)) z = r)
    (off : z ∉ range M.path) : M.sideBit A z = true ↔ A.cw M.left.point z M.right.point :=
  (M.sideBit_iff A z).trans (M.side_boundary B A level off)

private theorem segment_ext
    (ext : ∀ t ∈ uIcc x y, r ≤ D.band q.c (P.edgePath g t)) (u : I) :
    r ≤ tubeHeight (range (D.spine q.c)) ((D.path g ∘ chordTime x y) u) := by
  have h := ext _ (chordTime_mem x y u)
  rw [PlanarDrawing.band, Function.comp_apply, D.realize g _] at h
  exact h

theorem segment_disjoint
    (ext : ∀ t ∈ uIcc x y, r ≤ D.band q.c (P.edgePath g t))
    (disj : Disjoint (range M.path) (D.path g '' uIcc x y)) :
    ((M.sideBit A (D.path g x)).toNat : ℤ) - (M.sideBit A (D.path g y)).toNat = 0 := by
  have same := M.side_path A ((D.path_continuous g).comp (chordTime_continuous x y))
    (segment_ext ext) (fun t mem => disjoint_left.mp disj mem ⟨_, chordTime_mem x y t, rfl⟩)
  rw [Function.comp_apply, Function.comp_apply, chordTime_zero, chordTime_one,
    ← M.sideBit_iff, ← M.sideBit_iff] at same
  rw [Bool.eq_iff_iff.mpr same, sub_self]

private theorem segment_ray (C : CrossBlocks D)
    (ind : theta2610SimpleGraph.mustCross g q.f = true)
    (ne : x ≠ y) {t : I} (ht : t ∈ Ioo (0 : I) 1)
    (atCross : chordTime x y t = P.crossingParameter g q.f ind) (b : Bool) :
    StartsToward ((D.path g ∘ chordTime x y) ∘ chordTime t (if b then 1 else 0)) 0 1
      (orientRay b (orientRay (decide (x < y)) (C.frames.ray g q.f))) := by
  let u := chordTime x y ∘ chordTime t (if b then 1 else 0)
  have ct : Continuous u := (chordTime_continuous ..).comp (chordTime_continuous ..)
  have start : u 0 = P.crossingParameter g q.f ind := by simpa [u] using atCross
  have back := (chordTime_anti t 0).mpr ht.1
  have next := (chordTime_mono t 1).mpr ht.2
  rcases lt_or_gt_of_ne ne with lt | gt
  · have inc := (chordTime_mono x y).mpr lt
    rw [decide_eq_true lt]
    cases b
    · exact C.ray_toward ind ct start false (inc.comp_strictAnti back)
    · exact C.ray_toward ind ct start true (inc.comp next)
  · have dec := (chordTime_anti x y).mpr gt
    rw [decide_eq_false gt.not_gt]
    cases b
    · simp only [orientRay, Bool.false_eq_true, ↓reduceIte, neg_neg]
      exact C.ray_toward ind ct start true (dec.comp back)
    · exact C.ray_toward ind ct start false (dec.comp_strictMono next)

private theorem difference {p q a b c : Bool}
    (test : ∀ d : Bool, (if d then q else p) = true ↔
      sign a * sign b * sign c ≠ sign d) :
    (p.toNat : ℤ) - q.toNat = sign a * sign b * sign c := by
  revert p q a b c
  decide

include B in
theorem segment_crossing (C : CrossBlocks D) (ex : ExactArcs T)
    (ne : x ≠ y) (ext : ∀ t ∈ uIcc x y, r ≤ D.band q.c (P.edgePath g t))
    (offX : D.path g x ∉ range M.path) (offY : D.path g y ∉ range M.path) (fg : q.f ≠ g)
    (hit : (range M.path ∩ D.path g '' uIcc x y).Nonempty) :
    ((M.sideBit A (D.path g x)).toNat : ℤ) - (M.sideBit A (D.path g y)).toNat =
      sign (decide (M.left.z < M.right.z)) * sign (decide (x < y)) *
        sign (C.frames.sign q.f g) := by
  let N := D.path g ∘ chordTime x y
  have ct : Continuous N := (D.path_continuous g).comp (chordTime_continuous ..)
  have start : N 0 = D.path g x := by simp [N]
  have stop : N 1 = D.path g y := by simp [N]
  rw [← chordTime_range, ← range_comp] at hit
  obtain ⟨_, ⟨i, rfl⟩, ⟨t, eq⟩⟩ := hit
  have ht : t ∈ Ioo (0 : I) 1 :=
    ⟨unitInterval.pos_iff_ne_zero.mpr fun h => offX ⟨i, eq.symm.trans (h ▸ start)⟩,
      unitInterval.lt_one_iff_ne_one.mpr fun h => offY ⟨i, eq.symm.trans (h ▸ stop)⟩⟩
  obtain ⟨fi, gt⟩ := (D.kTime_eq_iff ex fg (chordTime M.left.z M.right.z i)
    (chordTime x y t)).mp eq.symm
  have ind := (P.kTime_interior_iff fg).mp (fi ▸ M.stored_interior i)
  have rev := (theta2610SimpleGraph.mustCross_symm g q.f).trans ind
  have fgTime := fi.trans (P.kTime_cross fg ind)
  have gfTime := gt.trans (P.kTime_cross fg.symm rev)
  have residual : q.c.Residual g := by
    have away : ¬q.c.OnPath T (P.edgePath g x) := by
      intro on
      have low := B.adapted.path_in on
      rw [B.adapted.disks.interior_in] at low
      exact (ext x left_mem_uIcc).not_gt low
    have on := (range_iff P ex g _).mp ⟨x, rfl⟩
    exact ⟨fun h => away (.inl (h ▸ on)), fun h => away (.inr (h ▸ on))⟩
  have high : r < D.band q.c (M.run i) := by
    change r < D.band q.c (P.edgePath q.f (chordTime M.left.z M.right.z i))
    rw [fgTime]
    exact (MeetInput.mk q g residual ind).outside B
  obtain ⟨notStart, notEnd⟩ := M.not_endpoints high
  have hi : i ∈ Ioo (0 : I) 1 :=
    ⟨unitInterval.pos_iff_ne_zero.mpr (mt (congrArg M.run) notStart),
      unitInterval.lt_one_iff_ne_one.mpr (mt (congrArg M.run) notEnd)⟩
  have only (a b : I) (same : M.path a = N b) : a = i ∧ b = t := by
    obtain ⟨a', b'⟩ := (D.kTime_eq_iff ex fg (chordTime M.left.z M.right.z a)
      (chordTime x y b)).mp same
    exact ⟨chordTime_injective (M.faces.order B q.off).2 (a'.trans fi.symm),
      chordTime_injective ne (b'.trans gt.symm)⟩
  apply difference
  intro b
  have tr : Tripod (M.half i false) (N ∘ chordTime t (if b then 1 else 0)) (M.half i true) :=
    split_tripod M.path_continuous ct (M.path_injective B) hi ht eq.symm only b
  have read := M.side_germ B A tr (fun _ => segment_ext ext _)
    (M.half_toward B C ind hi fgTime false) (segment_ray C rev ne ht gfTime b)
    (M.half_toward B C ind hi fgTime true)
  change M.side A (N (chordTime t (if b then 1 else 0) 1)) ↔
    ¬ CycleCW (-orientRay (decide (M.left.z < M.right.z)) (C.frames.ray q.f g))
      (orientRay b (orientRay (decide (x < y)) (C.frames.ray g q.f)))
      (orientRay (decide (M.left.z < M.right.z)) (C.frames.ray q.f g)) at read
  rw [chordTime_one, C.cycle_sign ind, ← M.sideBit_iff] at read
  cases b <;> simpa only [Bool.false_eq_true, ↓reduceIte, start, stop] using read

end Db666.D2Geometry.MiddleChord
