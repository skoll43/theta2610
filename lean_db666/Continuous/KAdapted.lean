import KPort
import KSublevel
import KChart
import KSeparate

/-!
# K §2.1–2.3. Adaptation and exact coverage of the exterior

All quantifiers over radii refer to the same capped distance function.
A closed exterior portion on an edge is exactly the union of the legs
indexed by its exterior endpoints. This includes the boundary level.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S G} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e f : Fin G.numEdges} {r : ℝ}

namespace PlanarDrawing

structure KAdapted (D : PlanarDrawing P) (e : Fin G.numEdges) (r : ℝ) : Prop where
  width : 0 < r ∧ r < 1
  disks : DiskPair (tubeHeight (range (D.path e)) ∘ D.ψ) r
  chart : Nonempty (KChart D e r)
  pieces : D.KPieces e r
  sep : D.KSeparate e r
  vertices : ∀ v, ¬ Incident G e v →
    r < tubeHeight (range (D.path e)) (D.ψ (T.vertexPos v))

theorem k_adapted (D : PlanarDrawing P) (ex : ExactArcs T) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ e, D.KAdapted e r := by
  refine eventually_all.mpr fun e => ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one), D.k_disks e,
    D.k_chart e, D.k_sublevels ex e, D.k_separate ex e, D.k_vertices ex e]
    with r small disks chart pieces sep vertices
  exact ⟨small,disks,chart,pieces,sep,vertices⟩

namespace KAdapted

variable (B : D.KAdapted e r)
include B

theorem inside (z : I) : tubeHeight (range (D.path e)) (D.path e z) < r := by
  rw [tubeHeight_coe,Metric.infDist_zero_of_mem (mem_range_self z)]
  exact (min_le_right _ _).trans_lt B.width.1

theorem exterior (f : Fin G.numEdges) (u : I) :
    r ≤ tubeHeight (range (D.path e)) (D.path f u) ↔
      ∃ v z, ¬ Incident G e v ∧ KLegTime D e r v f z ∧ u ∈ uIcc (terminalTime G v f) z := by
  refine ⟨fun high => ?_, ?_⟩
  · have hfe : f ≠ e := by
      rintro rfl
      exact high.not_gt (B.inside u)
    obtain ⟨a,b,j,cov⟩ := B.pieces f hfe
    have ends : (u ≤ a ∧ 0 < P.kTime f e hfe) ∨ (b ≤ u ∧ P.kTime f e hfe < 1) := by
      rcases high.eq_or_lt with eq|gt
      · exact ((j.exits cov u).mp eq.symm).imp (fun h => ⟨h.1.le,h.2⟩) (fun h => ⟨h.1.ge,h.2⟩)
      rcases (Piece.outside_iff cov u).mp gt with lo|hi
      · exact .inl ⟨lo.le,lt_of_le_of_lt unitInterval.nonneg' (lo.trans_le j.before)⟩
      · exact .inr ⟨hi.le,j.after.trans_lt (hi.trans_le unitInterval.le_one')⟩
    rcases ends with ⟨ua,lt⟩|⟨bu,lt⟩
    · have off := mt (P.kTime_zero_iff hfe).mpr lt.ne'
      have start : terminalTime G (G.endpoints f).1 f = 0 := by simp [terminalTime]
      obtain ⟨lo,_,level⟩ := j.incoming lt
      refine ⟨_,a,off,⟨.inl rfl,start.trans_ne lo.ne,level,?_⟩,?_⟩
      · rw [start,uIcc_of_le lo.le]
        exact fun t ht ne => lt_of_not_ge fun low => ne (le_antisymm ht.2 ((cov t).mp low).1)
      · rw [start,uIcc_of_le lo.le]
        exact ⟨unitInterval.nonneg',ua⟩
    · have off := mt (P.kTime_one_iff hfe).mpr lt.ne
      have start : terminalTime G (G.endpoints f).2 f = 1 := by
        simp [terminalTime,(G.no_loops f).symm]
      obtain ⟨_,hi,level⟩ := j.outgoing lt
      refine ⟨_,b,off,⟨.inr rfl,start.trans_ne hi.ne',level,?_⟩,?_⟩
      · rw [start,uIcc_of_ge hi.le]
        exact fun t ht ne => lt_of_not_ge fun low => ne (le_antisymm ((cov t).mp low).2 ht.1)
      · rw [start,uIcc_of_ge hi.le]
        exact ⟨bu,unitInterval.le_one'⟩
  · rintro ⟨v,z,_,l,h⟩
    by_cases eq : u = z
    · exact eq.symm ▸ l.level.ge
    · exact (l.outside u h eq).le

theorem boundary (f : Fin G.numEdges) (u : I) :
    tubeHeight (range (D.path e)) (D.path f u) = r ↔
      ∃ x : KPortAt D e r, x.f = f ∧ x.z = u := by
  constructor
  · intro level
    obtain ⟨v,z,off,l,h⟩ := (B.exterior f u).mp level.ge
    exact ⟨⟨f,v,z,B.width.1,off,l⟩,rfl,by_contra fun ne => (l.outside u h (Ne.symm ne)).ne level.symm⟩
  · rintro ⟨x,rfl,rfl⟩
    exact x.level

theorem port {v : Fin G.numVerts} (inc : Incident G f v) (off : ¬ Incident G e v) :
    ∃! x : KPortAt D e r, x.f = f ∧ x.v = v := by
  obtain ⟨z,l,_⟩ := B.pieces.leg inc off
  exact ⟨⟨f,v,z,B.width.1,off,l⟩,⟨rfl,rfl⟩,fun x h => x.ext h.1 h.2⟩

end KAdapted
end PlanarDrawing
end Db666.D2Geometry
