import KLegTime
import KContact
import D2DirectBand

/-!
# K §2.3. A port for each exterior incidence

The same time is used for the end of the exterior leg and the end of the
short branch from the contact inside the band.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S G} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e f : Fin G.numEdges} {r : ℝ}

def PlanarDrawing.KPieces (D : PlanarDrawing P) (e : Fin G.numEdges) (r : ℝ) : Prop :=
  ∀ f (hfe : f ≠ e), ∃ a b,
    Piece (fun z => tubeHeight (range (D.path e)) (D.path f z)) r (P.kTime f e hfe) a b ∧
    ∀ z, tubeHeight (range (D.path e)) (D.path f z) ≤ r ↔ z ∈ Icc a b

structure KPortAt (D : PlanarDrawing P) (e : Fin G.numEdges) (r : ℝ) where
  f : Fin G.numEdges
  v : Fin G.numVerts
  z : I
  pos : 0 < r
  off : ¬ Incident G e v
  leg : KLegTime D e r v f z

theorem KLegTime.unique {v : Fin G.numVerts} {z w : I}
    (l : KLegTime D e r v f z) (m : KLegTime D e r v f w) : z = w := by
  by_contra ne
  have a : z ∉ uIcc (terminalTime G v f) w :=
    fun h => (m.outside z h ne).ne l.level.symm
  have b : w ∉ uIcc (terminalTime G v f) z :=
    fun h => (l.outside w h (Ne.symm ne)).ne m.level.symm
  rcases terminalTime_end G v f with h|h
  · rw [h,uIcc_of_le unitInterval.nonneg'] at a b
    exact (le_total z w).elim (fun k => a ⟨unitInterval.nonneg',k⟩)
      (fun k => b ⟨unitInterval.nonneg',k⟩)
  · rw [h,uIcc_of_ge unitInterval.le_one'] at a b
    exact (le_total z w).elim (fun k => b ⟨k,unitInterval.le_one'⟩)
      (fun k => a ⟨k,unitInterval.le_one'⟩)

theorem PlanarDrawing.KPieces.leg (B : D.KPieces e r) {v : Fin G.numVerts}
    (inc : Incident G f v) (off : ¬ Incident G e v) : ∃! z, KLegTime D e r v f z := by
  have hfe : f ≠ e := fun h => off (h ▸ inc)
  obtain ⟨a,b,j,cov⟩ := B f hfe
  have ne := mt (P.kTime_terminal_iff hfe inc).mp off
  suffices ∃ z, KLegTime D e r v f z by
    obtain ⟨z,l⟩ := this
    exact ⟨z,l,fun _ m => m.unique l⟩
  rcases terminalTime_end G v f with h|h
  · rw [h] at ne
    obtain ⟨lo,_,level⟩ := j.incoming (lt_of_le_of_ne unitInterval.nonneg' (Ne.symm ne))
    refine ⟨a,inc,h.trans_ne lo.ne,level,?_⟩
    rw [h, uIcc_of_le lo.le]
    intro u hu neq
    exact lt_of_not_ge fun k => neq (le_antisymm hu.2 ((cov u).mp k).1)
  · rw [h] at ne
    obtain ⟨_,hi,level⟩ := j.outgoing (lt_of_le_of_ne unitInterval.le_one' ne)
    refine ⟨b,inc,h.trans_ne hi.ne',level,?_⟩
    rw [h, uIcc_of_ge hi.le]
    intro u hu neq
    exact lt_of_not_ge fun k => neq (le_antisymm ((cov u).mp k).2 hu.1)

namespace KPortAt

variable (x : KPortAt D e r)

theorem ne : x.f ≠ e := fun h => x.off (Eq.mp (congrArg (fun d => Incident G d x.v) h) x.leg.inc)
noncomputable def t := P.kTime x.f e x.ne
noncomputable def i := P.kTime e x.f x.ne.symm
def point : Plane := D.path x.f x.z

theorem hit : D.path e x.i = D.path x.f x.t := D.kTime_symm x.ne.symm
theorem level : tubeHeight (range (D.path e)) x.point = r := x.leg.level

theorem ext {y : KPortAt D e r} (hf : x.f = y.f) (hv : x.v = y.v) : x = y := by
  obtain ⟨f,v,z,_,off,l⟩ := x
  obtain ⟨g,w,u,_,_,m⟩ := y
  change f = g at hf
  change v = w at hv
  subst g w
  obtain rfl := l.unique m
  rfl

theorem side : (terminalTime G x.v x.f = 0 ∧ x.z < x.t) ∨
    (terminalTime G x.v x.f = 1 ∧ x.t < x.z) := by
  have h : x.t ∉ uIcc (terminalTime G x.v x.f) x.z →
      (terminalTime G x.v x.f = 0 ∧ x.z < x.t) ∨
      (terminalTime G x.v x.f = 1 ∧ x.t < x.z) := by
    intro out
    rcases terminalTime_end G x.v x.f with a|a
    · rw [a,uIcc_of_le unitInterval.nonneg'] at out
      exact .inl ⟨a,lt_of_not_ge fun k => out ⟨unitInterval.nonneg',k⟩⟩
    · rw [a,uIcc_of_ge unitInterval.le_one'] at out
      exact .inr ⟨a,lt_of_not_ge fun k => out ⟨k,unitInterval.le_one'⟩⟩
  apply h
  intro inside
  have low : tubeHeight (range (D.path e)) (D.path x.f x.t) ≤ 0 := by
    rw [← x.hit, tubeHeight_coe, Metric.infDist_zero_of_mem (mem_range_self x.i)]
    exact min_le_right _ _
  by_cases eq : x.t = x.z
  · rw [eq,x.leg.level] at low
    exact x.pos.not_ge low
  · exact (x.leg.outside _ inside eq).not_ge (low.trans x.pos.le)

theorem contact_ne : x.t ≠ x.z := x.side.elim (fun h => h.2.ne') (fun h => h.2.ne)

theorem low (B : D.KPieces e r) {u : I} (hu : u ∈ uIcc x.t x.z) :
    tubeHeight (range (D.path e)) (D.path x.f u) ≤ r := by
  obtain ⟨a,b,j,cov⟩ := B x.f x.ne
  exact (cov u).mpr (uIcc_subset_Icc ⟨j.before,j.after⟩ ((cov x.z).mp x.leg.level.le) hu)

end KPortAt
end Db666.D2Geometry
