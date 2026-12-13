import D2Facing
import D2BandTripod

/-!
# D2-02. Uniqueness of the two ports of the middle chord

The test for a port is intrinsic to the drawing. Its contact selects the
arm of the cut, and the boundary parameter must lie strictly between the
two contact parameters. This rejects the two outer ports of a mid chord.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {D : PlanarDrawing P} {c : Cut G} {r : ℝ}
variable {f : Fin G.numEdges} {X Y : BandPortAt D c r}

/-- This order test is unchanged when the stored orientation is reversed. -/
def BetweenContacts (x z y : I) : Prop := (x < z ∧ z < y) ∨ (y < z ∧ z < x)

/-- The two ports remain labelled by the arms and are actual boundary
points of the common band. No Boolean field is used in the definition. -/
structure FacingPorts (f : Fin G.numEdges) (X Y : BandPortAt D c r) : Prop where
  edge₁ : X.f = f
  edge₂ : Y.f = f
  contact₁ : Contact T f c.e1 c.u c.v1 (P.edgePath f X.t)
  contact₂ : Contact T f c.e2 c.u c.v2 (P.edgePath f Y.t)
  toward₁ : BetweenContacts X.t X.z Y.t
  toward₂ : BetweenContacts Y.t Y.z X.t

theorem BetweenContacts.direction {x z y : I} (h : BetweenContacts x z y) :
    if decide (x < y) then x < z else z < x := by
  rcases h with ⟨l,r⟩ | ⟨l,r⟩
  · simpa [l.trans r] using l
  · simpa [(l.trans r).not_gt] using r

namespace FacingPorts

variable {x y a b l d : I}

private theorem same_time {e : Fin G.numEdges} {u v : Fin G.numVerts}
    (h : Contact T f e u v (P.edgePath f x)) (k : Contact T f e u v (P.edgePath f y)) :
    x = y :=
  P.injective f ((k.unique _).mp ((h.unique _).mpr rfl))

private theorem on_piece (hf : X.f = f)
    (j : Piece (D.band c ∘ P.edgePath f) r X.t a b) :
    X.z ∈ Icc a b ∧ (D.band c ∘ P.edgePath f) X.z = r := by
  subst f
  obtain ⟨_,_,part,mem⟩ := X.fiber.piece
  obtain ⟨rfl,rfl⟩ := part.unique j
  exact ⟨mem,X.fiber.level⟩

theorem coordinates (H : FacingPorts f X Y)
    (two : Two (D.band c ∘ P.edgePath f) r x y a b l d)
    (code : Coded P c f a x b l y d) :
    X.t = x ∧ Y.t = y ∧ X.z = facing x y a b ∧ Y.z = facing y x l d := by
  have tx := same_time H.contact₁ code.first
  have ty := same_time H.contact₂ code.second
  subst x y
  obtain ⟨mem₁,lev₁⟩ := on_piece H.edge₁ two.first
  obtain ⟨mem₂,lev₂⟩ := on_piece H.edge₂ two.second
  exact ⟨rfl,rfl,two.facing_unique mem₁ lev₁ H.toward₁,
    two.swap.facing_unique mem₂ lev₂ H.toward₂⟩

theorem intervals (H : FacingPorts f X Y) (B : D.DirectBand c r) (hu : ¬ Incident G f c.u) :
    ∃ a b l d, Two (D.band c ∘ P.edgePath f) r X.t Y.t a b l d ∧
      Coded P c f a X.t b l Y.t d ∧
      X.z = facing X.t Y.t a b ∧ Y.z = facing Y.t X.t l d ∧
      ProperChord (P.edgePath f) {p | r ≤ D.band c p} (min X.z Y.z) (max X.z Y.z) := by
  have hf : c.Residual f := H.edge₁ ▸ X.fiber.residual
  obtain ⟨x,y,a,b,l,d,two,code,proper⟩ := B.adapted.chords f hf hu
  obtain ⟨tx,ty,z,w⟩ := H.coordinates two code
  subst x y
  exact ⟨a,b,l,d,two,code,z,w,by rw [z,w]; exact two.facing_proper proper⟩

theorem order (H : FacingPorts f X Y) (B : D.DirectBand c r) (hu : ¬ Incident G f c.u) :
    (X.z < Y.z ↔ X.t < Y.t) ∧ X.z ≠ Y.z := by
  obtain ⟨_,_,_,_,two,_,z,w,_⟩ := H.intervals B hu
  rw [z,w]
  exact ⟨two.facing_lt,two.facing_ne⟩

theorem unique (H : FacingPorts f X Y) {U V : BandPortAt D c r} (K : FacingPorts f U V)
    (B : D.DirectBand c r) (exactArcs : ExactArcs T) (hu : ¬ Incident G f c.u) :
    X = U ∧ Y = V := by
  obtain ⟨_,_,_,_,two,code,z,w,_⟩ := H.intervals B hu
  obtain ⟨_,_,u,v⟩ := K.coordinates two code
  constructor
  · apply BandPortAt.point_injective B exactArcs
    rw [BandPortAt.point,BandPortAt.point,H.edge₁,K.edge₁,z,u]
  · apply BandPortAt.point_injective B exactArcs
    rw [BandPortAt.point,BandPortAt.point,H.edge₂,K.edge₂,w,v]

end FacingPorts

theorem PlanarDrawing.DirectBand.middle_ports (B : D.DirectBand c r) (exactArcs : ExactArcs T)
    (hf : c.Residual f) (hu : ¬ Incident G f c.u) :
    ∃! pair : BandPortAt D c r × BandPortAt D c r, FacingPorts f pair.1 pair.2 := by
  obtain ⟨x,y,a,b,l,d,two,code,_⟩ := B.adapted.chords f hf hu
  obtain ⟨mem₁,level₁,between₁⟩ := two.facing_spec
  obtain ⟨mem₂,level₂,between₂⟩ := two.swap.facing_spec
  have on₁ : c.OnPath T (P.edgePath f x) := .inl (((code.first.unique _).mpr rfl).2)
  have on₂ : c.OnPath T (P.edgePath f y) := .inr (((code.second.unique _).mpr rfl).2)
  obtain ⟨i,eq⟩ := (D.on_spine exactArcs c f x).mpr on₁
  obtain ⟨j,eq'⟩ := (D.on_spine exactArcs c f y).mpr on₂
  let U : BandPortAt D c r := ⟨f,x,facing x y a b,i,
    ⟨hf,level₁,on₁,a,b,two.first,mem₁⟩,eq⟩
  let V : BandPortAt D c r := ⟨f,y,facing y x l d,j,
    ⟨hf,level₂,on₂,l,d,two.second,mem₂⟩,eq'⟩
  have H : FacingPorts f U V := ⟨rfl,rfl,code.first,code.second,between₁,between₂⟩
  refine ⟨(U,V),H,fun pair K => ?_⟩
  exact Prod.ext (K.unique H B exactArcs hu).1 (K.unique H B exactArcs hu).2

end Db666.D2Geometry
