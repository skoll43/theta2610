import D2Terminal
import D2CapStar
import D2HubStar

/-!
# Local rotations and the three stars of a cut

The rotation lists below are fixed for the whole graph. For a given
straightening the only angular input is their counterclockwise order
on the outgoing rays. Terminal parameters, uniqueness of the exit points,
and their actual positions on the perimeter are derived.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder D2Corners

structure Rotations (G : SimpleGraphFin) where
  star : Fin G.numVerts → List (Fin G.numEdges)
  nodup : ∀ v, (star v).Nodup
  incident : ∀ v e, e ∈ star v ↔ Incident G e v

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {A : Straight P c} {R : Rotations G}

noncomputable def Straight.edge (A : Straight P c) (e : Fin G.numEdges) : I → Sphere :=
  A.φ ∘ P.edgePath e

/-- At an outer vertex the cut edge provides the reference germ. -/
structure EndDirections (R : Rotations G) (A : Straight P c) (v : Fin G.numVerts)
    (ref : Fin G.numEdges) (x : ℝ) where
  p : Fin G.numEdges → Plane
  ray : ∀ e ∈ cornerListCW (R.star v) ref, LocalRay (A.edge e) (terminalTime G v e) x (p e)
  ccw : (afterRefCCW (R.star v) ref).Pairwise
    (fun i j => RayCW (capFrame x (p j)) (capFrame x (p i)))

structure StarDirections (R : Rotations G) (A : Straight P c) where
  first : EndDirections R A c.v1 c.e1 (-1)
  second : EndDirections R A c.v2 c.e2 1
  p : Fin G.numEdges → Plane
  left : p c.e1 = (-1,0)
  right : p c.e2 = (1,0)
  ray : ∀ e ∈ R.star c.u, c.Residual e → LocalRay (A.edge e) (terminalTime G c.u e) 0 (p e)
  ccw : (afterRefCCW (R.star c.u) c.e1).Pairwise (fun i j => RayCW (-(p j)) (-(p i)))

private noncomputable def dilate (M : ℝ) (p : Plane) : Plane := (p.1, M * p.2)

private theorem dilate_neg (M : ℝ) (p : Plane) : dilate M (-p) = -(dilate M p) := by
  simp [dilate]

private theorem dilate_frame (M x : ℝ) (p : Plane) :
    dilate M (capFrame x p) = capFrame x (dilate M p) := by
  unfold capFrame
  split
  · rfl
  · exact dilate_neg M p

noncomputable def EndDirections.scale {v ref x} (d : EndDirections R A v ref x)
    (M : ℝ) (hm : 0 < M) : EndDirections R (A.scale M hm) v ref x where
  p := dilate M ∘ d.p
  ray e he := (d.ray e he).scale M hm
  ccw := by
    apply d.ccw.imp
    intro i j h
    rw [Function.comp_apply, Function.comp_apply, ← dilate_frame, ← dilate_frame]
    exact (rayCW_verticalScale hm _ _).mpr h

noncomputable def StarDirections.scale (d : StarDirections R A) (M : ℝ) (hm : 0 < M) :
    StarDirections R (A.scale M hm) where
  first := d.first.scale M hm
  second := d.second.scale M hm
  p := dilate M ∘ d.p
  left := by simp [dilate, d.left]
  right := by simp [dilate, d.right]
  ray e he hr := (d.ray e he hr).scale M hm
  ccw := by
    apply d.ccw.imp
    intro i j h
    rw [Function.comp_apply, Function.comp_apply, ← dilate_neg, ← dilate_neg]
    exact (rayCW_verticalScale hm _ _).mpr h

/-- Collect the incidence facts shared by both outer stars. -/
structure CapAt (R : Rotations G) (A : Straight P c) (v : Fin G.numVerts)
    (ref : Fin G.numEdges) (x : ℝ) : Prop where
  member : ref ∈ R.star v
  path : c.OnPath T (T.vertexPos v)
  number : x = -1 ∨ x = 1
  location : A.φ (T.vertexPos v) = ((x,0) : Plane)
  residual : ∀ e ∈ cornerListCW (R.star v) ref, c.Residual e

theorem Rotations.first (R : Rotations G) (A : Straight P c) : CapAt R A c.v1 c.e1 (-1) := by
  have mem := (R.incident c.v1 c.e1).mpr ((c.ends1.incident _).mpr (.inr rfl))
  refine ⟨mem, (c.vertex_on_path T _).mpr (.inr (.inl rfl)), .inl rfl, A.vertices.1, ?_⟩
  intro e he
  obtain ⟨h,ne⟩ := (mem_corner_iff (R.nodup _) mem).mp he
  refine ⟨ne, ?_⟩
  rintro rfl
  have bad := (c.ends2.incident _).mp ((R.incident _ _).mp h)
  exact bad.elim c.vertices_distinct.1.symm c.vertices_distinct.2.2

theorem Rotations.second (R : Rotations G) (A : Straight P c) : CapAt R A c.v2 c.e2 1 := by
  have mem := (R.incident c.v2 c.e2).mpr ((c.ends2.incident _).mpr (.inr rfl))
  refine ⟨mem, (c.vertex_on_path T _).mpr (.inr (.inr rfl)), .inr rfl, A.vertices.2.2, ?_⟩
  intro e he
  obtain ⟨h,ne⟩ := (mem_corner_iff (R.nodup _) mem).mp he
  refine ⟨?_,ne⟩
  rintro rfl
  have bad := (c.ends1.incident _).mp ((R.incident _ _).mp h)
  exact bad.elim c.vertices_distinct.2.1.symm c.vertices_distinct.2.2.symm

theorem EndDirections.star {v ref x} (d : EndDirections R A v ref x)
    (strict : A.Strict) (outer : CapAt R A v ref x) :
    CapStar (R.star v) ref x A.edge (terminalTime G v) d.p := by
  have pos (e) (he : e ∈ cornerListCW (R.star v) ref) :
      P.edgePath e (terminalTime G v e) = T.vertexPos v :=
    terminal_pos P ((R.incident _ _).mp ((mem_corner_iff (R.nodup _) outer.member).mp he).1)
  refine ⟨R.nodup _, outer.member, outer.number, ?_, ?_, ?_, d.ray, d.ccw⟩
  · intro e he
    exact (congrArg A.φ (pos e he)).trans outer.location
  · exact fun e he => A.radial _ (outer.residual e he) _ ((pos e he).symm ▸ outer.path)
  · exact fun e he => strict _ (outer.residual e he) _ ((pos e he).symm ▸ outer.path)

theorem StarDirections.hub (d : StarDirections R A) (strict : A.Strict) :
    HubStar (R.star c.u) c.e1 c.e2 A.edge (terminalTime G c.u) d.p := by
  have on := (c.vertex_on_path T c.u).mpr (.inl rfl)
  have pos (e) (he : e ∈ R.star c.u) := terminal_pos P ((R.incident c.u e).mp he)
  refine ⟨R.nodup _, (R.incident _ _).mpr ((c.ends1.incident _).mpr (.inl rfl)),
    (R.incident _ _).mpr ((c.ends2.incident _).mpr (.inl rfl)), d.left, d.right,
    ?_, ?_, ?_, fun e he h₁ h₂ => d.ray e he ⟨h₁,h₂⟩, d.ccw⟩
  · exact fun e he _ _ => (congrArg A.φ (pos e he)).trans A.vertices.2.1
  · exact fun e he h₁ h₂ => A.radial e ⟨h₁,h₂⟩ _ ((pos e he).symm ▸ on)
  · exact fun e he h₁ h₂ => strict e ⟨h₁,h₂⟩ _ ((pos e he).symm ▸ on)

end Db666.D2Geometry
