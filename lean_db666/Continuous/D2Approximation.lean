import D2GapPolygon
import D2FineMesh
import D2Rays
import D2SystemTurns

/-!
# Arbitrarily close polygonal representatives

First refine the mesh so that each gap is small. Then cut tiny disjoint
balls about its nodes and replace the inner portions by radii. Finally
polygonize the middles in disjoint open tubes. The intermediate radii
need not line up across a crossing. A germ which was affine to begin
with is preserved with its actual parametrization.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

namespace ArcSystem

variable {E : Type} (A : ArcSystem E)

def AffineAt (f : I → Plane) (t : I) : Prop :=
  ∃ p v : Plane, ∀ᶠ z in 𝓝 t, f z = (p.1 + (z : ℝ)*v.1,p.2 + (z : ℝ)*v.2)

theorem AffineAt.congr {f g : I → Plane} {t : I} (h : AffineAt f t)
    (same : g =ᶠ[𝓝 t] f) : AffineAt g t := by
  obtain ⟨p,v,line⟩ := h
  exact ⟨p,v,same.trans line⟩

structure Approx (F : E → I → Plane) (ε : ℝ) : Prop where
  cont : ∀ e, Continuous (F e)
  same : ∀ e d t u, F e t = F d u ↔ A.f e t = A.f d u
  fix : ∀ e, ∀ t ∈ A.mesh e, F e t = A.f e t
  close : ∀ e t, dist (F e t) (A.f e t) < ε

namespace Approx

variable {A} {F : E → I → Plane} {ε : ℝ} (h : A.Approx F ε)
include h

theorem inj (e : E) : Function.Injective (F e) :=
  fun t u eq => A.inj e ((h.same e e t u).mp eq)

theorem fiber {p : Plane} (hp : A.Node p) (e : E) (t : I) :
    F e t = p ↔ A.f e t = p := by
  obtain ⟨d,u,hu,rfl⟩ := hp
  exact (congrArg (fun x => F e t = x) (h.fix d u hu)).symm.to_iff.trans (h.same e d t u)

theorem mono {δ : ℝ} (le : ε ≤ δ) : A.Approx F δ :=
  ⟨h.cont,h.same,h.fix,fun e t => (h.close e t).trans_le le⟩

def system : ArcSystem E where
  f := F
  mesh := A.mesh
  zero := A.zero
  one := A.one
  cont := h.cont
  inj := h.inj
  hit ne eq := A.hit ne ((h.same _ _ _ _).mp eq)

theorem trans {G : E → I → Plane} {δ : ℝ} (k : h.system.Approx G δ) :
    A.Approx G (δ + ε) :=
  ⟨k.cont,fun e d t u => (k.same e d t u).trans (h.same e d t u),
    fun e t ht => (k.fix e t ht).trans (h.fix e t ht),
    fun e t => (dist_triangle _ (F e t) _).trans_lt (add_lt_add (k.close e t) (h.close e t))⟩

end Approx

/-- The approximation preserves all incidences, marks and affine germs. -/
theorem polygonal_approx [Finite E] {ε : ℝ} (pos : 0 < ε) :
    ∃ F, A.Approx F ε ∧ (∀ e, Nonempty (Polyline (F e))) ∧
      ∀ e, ∀ t ∈ A.mesh e, AffineAt (A.f e) t → F e =ᶠ[𝓝 t] A.f e := by
  let η := ε / 4
  have small : 0 < η := by unfold η; positivity
  obtain ⟨M,mf,sub,fine⟩ := A.fine_mesh small
  obtain ⟨R,tips,close,germs⟩ := M.rays small
  let W := fun i : R.system.Gap => Metric.ball (M.f i.e i.a) (η + η)
  have inside (i : R.system.Gap) (t : I) (ht : t ∈ Icc i.a i.b) :
      R.system.f i.e t ∈ W i := by
    let j : M.Gap := ⟨i.e,i.a,i.b,i.seq⟩
    exact Metric.mem_ball.mpr ((dist_triangle _ (M.f i.e t) _).trans_lt
      (add_lt_add (close i.e t) (fine j t ht)))
  obtain ⟨B,pieces,localEq,inW⟩ := R.system.polygonize tips W (fun _ => Metric.isOpen_ball) inside
  refine ⟨B.glue,⟨B.continuous,?_,?_,?_⟩,B.polygonal pieces,?_⟩
  · intro e d t u
    exact (B.glue_same e d t u).trans ((R.glue_same e d t u).trans (by rw [mf]))
  · intro e t ht
    have mark := sub e ht
    exact (B.at_mark e mark).trans ((R.at_mark e mark).trans (by rw [mf]))
  · intro e t
    obtain ⟨i,rfl,ht⟩ := R.system.cover e t
    let j : M.Gap := ⟨i.e,i.a,i.b,i.seq⟩
    have d := Metric.mem_ball.mp (inW i t ht)
    rw [← mf]
    apply (dist_triangle _ (M.f i.e i.a) _).trans_lt
    rw [dist_comm (M.f i.e i.a)]
    exact (add_lt_add d (fine j t ht)).trans (by unfold η; linarith)
  · intro e t ht ha
    rw [← mf] at ha ⊢
    exact (localEq e t (sub e ht)).trans (germs e t (sub e ht) ha)

theorem polygonal_turns [Finite E] {ε : ℝ} (pos : 0 < ε) :
    ∃ F, A.Approx F ε ∧ (∀ e, Nonempty (Polyline (F e))) ∧ A.SameTurns F := by
  obtain ⟨δ,hd,stable⟩ := A.stable_turns
  obtain ⟨F,app,poly,_⟩ := A.polygonal_approx (lt_min pos hd)
  exact ⟨F,app.mono (min_le_left ..),poly,
    stable F app.cont app.same (app.mono (min_le_right ..)).close⟩

end ArcSystem
end Db666.D2Geometry
