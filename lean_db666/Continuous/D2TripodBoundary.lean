import D2TripodGerm
import D2ShrinkFan
import D2BandChart
import D2BandTripod

/-!
# The actual clockwise order on the common frontier

Transport a tripod through an ambient isotopy and shrink it inside the
square. Its endpoint order is its local order, including when two arms
start in opposite directions. Applied to three ports, the branch point
lies at the median of the three spine times, with ties allowed.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

variable {f g h : I → Plane}

theorem Fork.map (a : Fork f g) {F : Plane → Plane} (inj : Function.Injective F) :
    Fork (F ∘ f) (F ∘ g) :=
  ⟨congrArg F a.1, fun i j e => a.2 i j (inj e)⟩

namespace Tripod

theorem map (a : Tripod f g h) (H : Plane ≃ₜ Plane) :
    Tripod (H ∘ f) (H ∘ g) (H ∘ h) :=
  ⟨H.continuous.comp a.first,H.continuous.comp a.second,H.continuous.comp a.third,
    a.fg.map H.injective,a.gh.map H.injective,a.hf.map H.injective⟩

theorem turn_map (a : Tripod f g h) {H : Plane ≃ₜ Plane} (iso : IsotopicToId H) :
    (a.map H).turn = a.turn := by
  obtain ⟨F,ct,start,last⟩ := iso
  have cont {k : I → Plane} (c : Continuous k) :
      Continuous (Function.uncurry (fun u => F u ∘ k)) :=
    ct.comp (continuous_fst.prodMk (c.comp continuous_snd))
  have shift := turn_invariant (cont a.first) (cont a.second) (cont a.third)
    (fun u => a.map (F u))
  refine (turn_congr _ (a.map (F 1)) ?_ ?_ ?_).trans
    (shift.symm.trans (turn_congr _ a ?_ ?_ ?_))
  all_goals funext t; simp only [Function.comp_apply,start,last]

theorem inverse_turn (a : Tripod f g h) {H : Plane ≃ₜ Plane} (iso : IsotopicToId H) :
    (a.map H.symm).turn = a.turn := by
  rw [← (a.map H.symm).turn_map iso]
  apply turn_congr <;> funext t <;> simp

open Metric

private theorem radial (k : I → Plane) (t : I) (ne : t ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ coneShrink k 0 t - coneShrink k 0 0 = s • k 1 :=
  ⟨t,show (0:I) < t from unitInterval.nonneg'.lt_of_ne ne.symm,by simp⟩

theorem square_turn (a : Tripod f g h) {r : ℝ} (pos : 0 < r)
    (if' : ∀ t, ‖f t‖ ≤ r) (ig : ∀ t, ‖g t‖ ≤ r) (ih : ∀ t, ‖h t‖ ≤ r)
    (ef : ‖f 1‖ = r) (eg : ‖g 1‖ = r) (eh : ‖h 1‖ = r) :
    0 < a.turn ↔ CycleCW (f 1) (g 1) (h 1) := by
  have mem {k : I → Plane} (hk : ∀ t, ‖k t‖ ≤ r) (t : I) : k t ∈ closedBall 0 r :=
    mem_closedBall_zero_iff.mpr (hk t)
  have cont {k : I → Plane} (ck : Continuous k) :
      Continuous (Function.uncurry (coneShrink k)) := coneShrink_continuous ck
  have tr (s : I) : Tripod (coneShrink f s) (coneShrink g s) (coneShrink h s) :=
    ⟨(cont a.first).uncurry_left s,(cont a.second).uncurry_left s,(cont a.third).uncurry_left s,
      ⟨coneShrink_common a.fg.1 s,coneShrink_disjoint pos (mem if') (mem ig) ef eg a.fg.2 s⟩,
      ⟨coneShrink_common a.gh.1 s,coneShrink_disjoint pos (mem ig) (mem ih) eg eh a.gh.2 s⟩,
      ⟨coneShrink_common a.hf.1 s,coneShrink_disjoint pos (mem ih) (mem if') eh ef a.hf.2 s⟩⟩
  have endEq := turn_congr (tr 1) a (funext (coneShrink_one f))
    (funext (coneShrink_one g)) (funext (coneShrink_one h))
  rw [← endEq, ← turn_invariant (cont a.first) (cont a.second) (cont a.third) tr]
  exact (tr 0).ray_turn (radial f) (radial g) (radial h)

end Tripod

open D2Incidence ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {D : PlanarDrawing P} {r : ℝ}

namespace BandChart

variable (A : BandChart D c r)

theorem tripod_cw {p q w : Plane} (a : Tripod f g h)
    (if' : ∀ t, tubeHeight (range (D.spine c)) (f t) ≤ r)
    (ig : ∀ t, tubeHeight (range (D.spine c)) (g t) ≤ r)
    (ih : ∀ t, tubeHeight (range (D.spine c)) (h t) ≤ r)
    (ef : tubeHeight (range (D.spine c)) (f 1) = r)
    (eg : tubeHeight (range (D.spine c)) (g 1) = r)
    (eh : tubeHeight (range (D.spine c)) (h 1) = r)
    (df : StartsToward f 0 1 p) (dg : StartsToward g 0 1 q) (dh : StartsToward h 0 1 w) :
    A.cw (f 1) (g 1) (h 1) ↔ CycleCW p q w := by
  have square := (a.map A.H.symm).square_turn A.pos
    (fun t => (A.inBand _).mpr (if' t)) (fun t => (A.inBand _).mpr (ig t))
    (fun t => (A.inBand _).mpr (ih t)) ((A.boundary _).mpr ef)
    ((A.boundary _).mpr eg) ((A.boundary _).mpr eh)
  rw [a.inverse_turn A.iso] at square
  exact square.symm.trans (a.germ_turn df dg dh)

theorem median {x y z : BandPortAt D c r} {p q w : Plane}
    (B : D.DirectBand c r) (exactArcs : ExactArcs T) (xy : x.i ≤ y.i) (yz : y.i ≤ z.i)
    (nxy : x.point ≠ y.point) (nyz : y.point ≠ z.point) (nzx : z.point ≠ x.point)
    (df : StartsToward (x.arm y.i) 0 1 p) (dg : StartsToward (y.arm y.i) 0 1 q)
    (dh : StartsToward (z.arm y.i) 0 1 w) :
    A.cw x.point y.point z.point ↔ CycleCW p q w := by
  have localOrder := A.tripod_cw (x.tripod y z B exactArcs xy yz nxy nyz nzx)
    (x.arm_inside B _) (y.arm_inside B _) (z.arm_inside B _)
    (by rw [x.arm_end]; exact x.level) (by rw [y.arm_end]; exact y.level)
    (by rw [z.arm_end]; exact z.level) df dg dh
  rwa [x.arm_end,y.arm_end,z.arm_end] at localOrder

end BandChart
end Db666.D2Geometry
