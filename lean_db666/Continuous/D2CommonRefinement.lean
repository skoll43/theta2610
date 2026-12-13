import D2Monotone
import D2ReblockCross
import D2Subdivision
import D2PolygonTheta

/-!
# A common subdivision for the cut charts

The edges not on a chosen path may straddle any of its hinge lines.
Subdivide them simultaneously for the words of all cuts. The finite
regularity test at each crossing ensures it is still strictly inside
a segment. The original signs and the two pole tests are preserved.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

variable {D : PlanarDrawing P}

def AxisWord.AvoidsCrossings (A : AxisWord D c) : Prop :=
  ∀ e f (hc : G.mustCross e f = true),
    A.word.Regular (D.path e (P.crossingParameter e f hc))

noncomputable def AxisWord.onSubdivision (A : AxisWord D c)
    (E : ∀ e, Polyline (D.path e)) (safe : ∀ e, (E e).Safe A.word) :
    Straightening (D.reblock E) c where
  word := A.word
  safe := safe
  left u _ := ⟨congrFun A.first u.1, congrFun A.first u.2⟩
  right u _ := ⟨congrFun A.second u.1, congrFun A.second u.2⟩

/-- A single finite subdivision of each path works for every cut.
The words and the Boolean sign table are unchanged. -/
theorem common_subdivision (C : CrossBlocks D) (A : ∀ c, AxisWord D c)
    (avoid : ∀ c, (A c).AvoidsCrossings) :
    ∃ (E : ∀ e, Polyline (D.path e)) (K : CrossBlocks (D.reblock E))
      (B : ∀ c, Straightening (D.reblock E) c),
      K.frames.sign = C.frames.sign ∧ (∀ c, (B c).word = (A c).word) ∧
      ∀ e, ∀ u ∈ (E e).blocks, ∃ b ∈ (D.poly e).blocks,
        u.1 ∈ Icc b.1 b.2 ∧ u.2 ∈ Icc b.1 b.2 := by
  classical
  let _ := finite_cuts G
  let _ := Fintype.ofFinite (Cut G)
  let ws := (Finset.univ : Finset (Cut G)).toList.map (fun c => (A c).word)
  choose E spec using fun e => (D.poly e).refine_words ws
  have safe (c : Cut G) (e : Fin G.numEdges) : (E e).Safe (A c).word :=
    (spec e).1 _ (List.mem_map.mpr ⟨c, by simp, rfl⟩)
  have inside : ∀ e f (hc : G.mustCross e f = true), ∃ b ∈ (E e).blocks,
      P.crossingParameter e f hc ∈ Ioo b.1 b.2 := by
    intro e f hc
    apply (spec e).2.2 _ ⟨_, C.member e f hc, C.inside e f hc⟩
    intro W h
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact avoid c e f hc
  obtain ⟨K,eq⟩ := C.reblock E inside
  exact ⟨E,K,fun c => (A c).onSubdivision E (safe c),eq,fun _ => rfl,fun e => (spec e).2.1⟩

/-- Construct the charts in the original parameters. This version is
independent of the graph and exports the geometry used by the SAT bridge. -/
theorem axis_charts (exactArcs : ExactArcs T) (C : CrossBlocks D)
    {R : Rotations G} (rot : D.Realizes R) (A : ∀ c, AxisWord D c)
    (avoid : ∀ c, (A c).AvoidsCrossings) :
    ∃ (F : Frames G) (charts : ∀ c, Straight P c),
      F.sign = C.frames.sign ∧
      (∀ c e t, (charts c).φ (P.edgePath e t) = ((A c).word.eval (D.path e t) : Sphere)) ∧
      (∀ c, Compatible F (charts c)) ∧ Nonempty (∀ c, StarDirections R (charts c)) := by
  obtain ⟨E,K,B,eq,words,_⟩ := common_subdivision C A avoid
  refine ⟨K.frames, fun c => (B c).chart exactArcs, eq, ?_,
    fun c => (B c).compatible K exactArcs,
    ⟨fun c => (B c).stars exactArcs (D.reblock_realizes E rot)⟩⟩
  intro c e t
  rw [(B c).chart_apply, Straightening.point, words]
  rfl

section Theta

open D2ThetaRotation Theta2610Encoder KSignedSum

/-- The original parametrization need not equal the horizontal coordinate.
Only the node orders and the crossing avoidance tests are used to build
the charts, in addition to the polygonal realization and its two pole tests. -/
theorem theta_monotone {U : TopologicalS2Thrackle S theta2610SimpleGraph}
    {Q : ParameterizedEdges U} {H : PlanarDrawing Q}
    (hrot : theta2610RotOf U = .rot1) (exactArcs : ExactArcs U)
    (C : CrossBlocks H) (poles : H.Poles) (paths : ∀ c, MonotonePath H c)
    (avoid : ∀ c, (paths c).axisWord.AvoidsCrossings) :
    let F := C.frames
    let primary := primaryAssign (Q.toCrossingPattern F.sign F.antisymm)
    (∀ d : Fin 36, U.origSigmaFin d = nextDart (extractTheta2610PoleBits U).1 d) ∧
    orderCNF.eval primary = true ∧
    ∃ (charts : ∀ c, Straight Q c),
      (∀ c e t, (charts c).φ (Q.edgePath e t) =
        ((paths c).axisWord.word.eval (H.path e t) : Sphere)) ∧
      ∃ (M : ℝ) (hm : 0 < M) (δ : ℝ), 0 < δ ∧
        ∀ r, 0 < r → r ≤ δ → ∀ c,
          OrientedCut (thetaRotations U) ((charts c).scale M hm) r F.sign ∧
          ∀ fn, Agrees 1939 primary fn → LiteralReadings ((charts c).scale M hm) r fn := by
  obtain ⟨F,charts,same,images,comp,⟨stars⟩⟩ :=
    axis_charts exactArcs C (H.poles_iff.mp poles) (fun c => (paths c).axisWord) avoid
  have pattern : Q.toCrossingPattern F.sign F.antisymm =
      Q.toCrossingPattern C.frames.sign C.frames.antisymm := by
    congr 1
  obtain ⟨darts,order,M,hm,δ,hd,all⟩ := theta_oriented hrot exactArcs F charts comp stars
  rw [pattern] at order
  rw [pattern, same] at all
  exact ⟨darts,order,charts,images,M,hm,δ,hd,all⟩

end Theta

end Db666.D2Geometry
