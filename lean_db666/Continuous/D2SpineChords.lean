import D2Branch
import D2BandCorners

/-!
# Directions along the two halves of the spine

Both arm parametrizations are embeddings. A short enough initial piece
on a chosen side of a spine vertex therefore lies on the outgoing affine
block of that arm, in either storage orientation.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

noncomputable def hubTime : I := ⟨1 / 2, by constructor <;> norm_num⟩

theorem hubTime_pos : 0 < hubTime :=
  show (0 : ℝ) < 1 / 2 by norm_num

theorem hubTime_lt_one : hubTime < 1 :=
  show (1 : ℝ) / 2 < 1 by norm_num

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

private theorem first_parameter (P : ParameterizedEdges T) (c : Cut G) {t : I}
    (ht : t ≤ hubTime) :
    ∃ u : I, (u : ℝ) = 2 * (t : ℝ) ∧
      cutPath P c t = orientedPath P c.e1 c.v1 c.u c.ends1.symm u := by
  have mem : 2 * (t : ℝ) ∈ I := (unitInterval.mul_pos_mem_iff zero_lt_two).mpr ⟨t.2.1, ht⟩
  refine ⟨⟨_, mem⟩, rfl, ?_⟩
  rw [cutPath, Path.trans_apply, dite_eq_left (show (t : ℝ) ≤ 1 / 2 from ht)]

private theorem second_parameter (P : ParameterizedEdges T) (c : Cut G) {t : I}
    (ht : hubTime ≤ t) :
    ∃ u : I, (u : ℝ) = 2 * (t : ℝ) - 1 ∧
      cutPath P c t = orientedPath P c.e2 c.u c.v2 c.ends2 u := by
  have mem : 2 * (t : ℝ) - 1 ∈ I := unitInterval.two_mul_sub_one_mem_iff.mpr ⟨ht, t.2.2⟩
  refine ⟨⟨_, mem⟩, rfl, ?_⟩
  have eq := Path.extend_trans_of_half_le (orientedPath P _ _ _ c.ends1.symm)
    (orientedPath P _ _ _ c.ends2) (show (1 : ℝ) / 2 ≤ t from ht)
  rwa [Path.extend_apply _ t.2, Path.extend_apply _ mem] at eq

theorem cutPath_hub (P : ParameterizedEdges T) (c : Cut G) :
    cutPath P c hubTime = T.vertexPos c.u := by
  obtain ⟨u, hu, eq⟩ := first_parameter P c (t := hubTime) le_rfl
  have last : u = 1 := Subtype.ext (by rw [hu]; norm_num [hubTime])
  rw [eq, last, Path.target]

namespace PlanarDrawing

variable (D : PlanarDrawing P)

theorem spine_hub (c : Cut G) : D.spine c hubTime = D.proj (T.vertexPos c.u) := by
  rw [spine, cutPath_hub]

private theorem terminal_germ (v : Fin G.numVerts) (e : Fin G.numEdges) :
    ∀ᶠ t in 𝓝 (terminalTime G v e), t ≠ terminalTime G v e →
      ∃ s : ℝ, 0 < s ∧ D.exitVector v e t = s • D.chord v e := by
  have near : ∀ᶠ t in 𝓝 (terminalTime G v e), t ≠ terminalTime G v e →
      Neighbour (D.path e) (terminalTime G v e) t := by
    rcases D.terminal_neighbour v e with ⟨eq, hw, p, u, line⟩ | ⟨eq, hw, p, u, line⟩
    · rw [eq]
      filter_upwards [Iio_mem_nhds hw] with z hz ne
      exact .inl ⟨rfl, unitInterval.nonneg'.lt_of_ne ne.symm, p, u,
        fun x hx => line x ⟨hx.1, hx.2.trans hz.le⟩⟩
    · rw [eq]
      filter_upwards [Ioi_mem_nhds hw] with z hz ne
      exact .inr ⟨rfl, unitInterval.le_one'.lt_of_ne ne, p, u,
        fun x hx => line x ⟨hz.le.trans hx.1, hx.2⟩⟩
  filter_upwards [near] with z hz ne
  exact (D.terminal_neighbour v e).parallel (hz ne)

theorem starts_terminal (v : Fin G.numVerts) (e : Fin G.numEdges) (j : I) :
    StartsToward (D.path e) (terminalTime G v e) j (D.chord v e) := by
  filter_upwards [D.terminal_germ v e] with t h _ ne using h ne

private theorem starts_arm {v : Fin G.numVerts} {e : Fin G.numEdges} {i j : I}
    (inc : Incident G e v) (hit : cutPath P c i = T.vertexPos v)
    (arm : ∀ᶠ t in 𝓝 i, t ∈ uIcc i j → t ≠ i →
      cutPath P c t ∈ range (P.edgePath e) ∧ cutPath P c t ≠ cutPath P c i) :
    StartsToward (D.spine c) i j (D.chord v e) := by
  let _ := D.ψ.symm.t2Space
  have emb := (P.edgePath e).continuous.isClosedEmbedding (P.injective e)
  have near := D.terminal_germ v e
  rw [emb.isEmbedding.isInducing.nhds_eq_comap, terminal_pos P inc, ← hit] at near
  obtain ⟨U, hu, sub⟩ := Filter.mem_comap.mp near
  filter_upwards [arm, (cutPath P c).continuous.continuousAt.preimage_mem_nhds hu]
    with t which ht inside ne
  obtain ⟨⟨z, eq⟩, away⟩ := which inside ne
  have same := (terminal_pos P inc).trans hit.symm
  have mem : P.edgePath e z ∈ U := eq.symm ▸ (show cutPath P c t ∈ U from ht)
  have nz : z ≠ terminalTime G v e := fun h => away (eq.symm.trans (h.symm ▸ same))
  rw [spine, spine, ← eq, ← same, D.proj_edge, D.proj_edge]
  exact sub (show z ∈ (P.edgePath e) ⁻¹' U from mem) nz

private theorem on_first {i t : I} (hi : i ≤ hubTime) (ht : t ≤ hubTime) (ne : t ≠ i) :
    cutPath P c t ∈ range (P.edgePath c.e1) ∧ cutPath P c t ≠ cutPath P c i := by
  obtain ⟨u, hu, atT⟩ := first_parameter P c ht
  obtain ⟨w, hw, atI⟩ := first_parameter P c hi
  obtain ⟨inj, cover⟩ := orientedPath_spec P _ _ _ c.ends1.symm
  rw [← cover, atT, atI]
  refine ⟨mem_range_self u, fun eq => ne (Subtype.ext ?_)⟩
  have := congrArg Subtype.val (inj eq)
  linarith

private theorem on_second {i t : I} (hi : hubTime ≤ i) (ht : hubTime ≤ t) (ne : t ≠ i) :
    cutPath P c t ∈ range (P.edgePath c.e2) ∧ cutPath P c t ≠ cutPath P c i := by
  obtain ⟨u, hu, atT⟩ := second_parameter P c ht
  obtain ⟨w, hw, atI⟩ := second_parameter P c hi
  obtain ⟨inj, cover⟩ := orientedPath_spec P _ _ _ c.ends2
  rw [← cover, atT, atI]
  refine ⟨mem_range_self u, fun eq => ne (Subtype.ext ?_)⟩
  have := congrArg Subtype.val (inj eq)
  linarith

theorem spine_first (c : Cut G) (j : I) :
    StartsToward (D.spine c) 0 j (D.chord c.v1 c.e1) := by
  apply D.starts_arm ((c.ends1.incident _).mpr (.inr rfl)) (cutPath P c).source
  filter_upwards [Iio_mem_nhds hubTime_pos] with t ht _ ne
  exact on_first hubTime_pos.le ht.le ne

theorem spine_last (c : Cut G) (j : I) :
    StartsToward (D.spine c) 1 j (D.chord c.v2 c.e2) := by
  apply D.starts_arm ((c.ends2.incident _).mpr (.inr rfl)) (cutPath P c).target
  filter_upwards [Ioi_mem_nhds hubTime_lt_one] with t ht _ ne
  exact on_second hubTime_lt_one.le ht.le ne

theorem spine_left (c : Cut G) {j : I} (hj : j < hubTime) :
    StartsToward (D.spine c) hubTime j (D.chord c.u c.e1) := by
  apply D.starts_arm ((c.ends1.incident _).mpr (.inl rfl)) (cutPath_hub P c)
  rw [uIcc_of_ge hj.le]
  exact Eventually.of_forall fun _ ht ne => on_first le_rfl ht.2 ne

theorem spine_right (c : Cut G) {j : I} (hj : hubTime < j) :
    StartsToward (D.spine c) hubTime j (D.chord c.u c.e2) := by
  apply D.starts_arm ((c.ends2.incident _).mpr (.inl rfl)) (cutPath_hub P c)
  rw [uIcc_of_le hj.le]
  exact Eventually.of_forall fun _ ht ne => on_second le_rfl ht.1 ne

end PlanarDrawing
end Db666.D2Geometry
