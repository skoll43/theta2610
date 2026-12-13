import D2Planar

/-!
# Outgoing chords at the ends of polygonal edges

Choose a nontrivial block at each terminal time in the original drawing.
Every straightening uses this same choice. At the final endpoint the block
is traversed backwards, so we reverse the half-plane tests as well.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

namespace PlanarDrawing

variable (D : PlanarDrawing P) (v : Fin G.numVerts) (e : Fin G.numEdges)

private theorem terminal_block :
    ∃ w : I, (terminalTime G v e = 0 ∧ 0 < w ∧ (0,w) ∈ (D.poly e).blocks) ∨
      (terminalTime G v e = 1 ∧ w < 1 ∧ (w,1) ∈ (D.poly e).blocks) := by
  rcases terminalTime_end G v e with first | last
  · obtain ⟨⟨a,b⟩, hb, ha, pos⟩ := (D.poly e).startBlock
    change a = 0 at ha
    subst a
    exact ⟨b, .inl ⟨first, pos, hb⟩⟩
  · obtain ⟨⟨a,b⟩, hb, he, pos⟩ := (D.poly e).endBlock
    change b = 1 at he
    subst b
    exact ⟨a, .inr ⟨last, pos, hb⟩⟩

noncomputable def near : I := (D.terminal_block v e).choose

theorem near_block :
    (terminalTime G v e = 0 ∧ 0 < D.near v e ∧ (0,D.near v e) ∈ (D.poly e).blocks) ∨
    (terminalTime G v e = 1 ∧ D.near v e < 1 ∧ (D.near v e,1) ∈ (D.poly e).blocks) :=
  (D.terminal_block v e).choose_spec

theorem near_ne : D.near v e ≠ terminalTime G v e := by
  rcases D.near_block v e with ⟨ht, hw, _⟩ | ⟨ht, hw, _⟩
  · exact ht.symm ▸ hw.ne'
  · exact ht.symm ▸ hw.ne

theorem factor_pos : 0 < |(D.near v e : ℝ) - (terminalTime G v e : ℝ)|⁻¹ :=
  inv_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr fun eq => D.near_ne v e (Subtype.ext eq)))

noncomputable def chord : Plane :=
  D.path e (D.near v e) - D.path e (terminalTime G v e)

end PlanarDrawing

theorem Move.Safe.symm {M : Move} {p q : Plane} (h : M.Safe p q) : M.Safe q p := by
  cases M with
  | affine => trivial
  | hinge => exact Or.imp And.symm And.symm h

theorem Word.Safe.symm {W : Word} {p q : Plane} (h : W.Safe p q) : W.Safe q p := by
  induction W generalizing p q with
  | nil => trivial
  | cons M W ih =>
    rw [Safe] at h ⊢
    exact ⟨h.1.symm, ih h.2⟩

theorem LocalRay.smul {g : I → Sphere} {t : I} {x : ℝ} {p : Plane}
    (ray : LocalRay g t x p) {k : ℝ} (hk : 0 < k) : LocalRay g t x (k • p) := by
  filter_upwards [ray] with z hz ne
  obtain ⟨s, hs, eq⟩ := hz ne
  refine ⟨s / k, div_pos hs hk, ?_⟩
  rwa [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hk.ne']

variable {D : PlanarDrawing P}

namespace Straightening

variable (B : Straightening D c)

theorem safe_near (v : Fin G.numVerts) (e : Fin G.numEdges) :
    B.word.Safe (D.path e (terminalTime G v e)) (D.path e (D.near v e)) := by
  rcases D.near_block v e with ⟨ht, _, block⟩ | ⟨ht, _, block⟩
  · rw [ht]
    exact B.safe e _ block
  · rw [ht]
    exact (B.safe e _ block).symm

theorem near_neighbour (v : Fin G.numVerts) (e : Fin G.numEdges) :
    Neighbour (B.point e) (terminalTime G v e) (D.near v e) := by
  let image := (D.poly e).image B.word (B.safe e)
  rcases D.near_block v e with ⟨ht, hw, block⟩ | ⟨ht, hw, block⟩
  · exact .inl ⟨ht, hw, image.linear (0,D.near v e) block⟩
  · exact .inr ⟨ht, hw, image.linear (D.near v e,1) block⟩

noncomputable def vector (v : Fin G.numVerts) (e : Fin G.numEdges) : Plane :=
  |(D.near v e : ℝ) - (terminalTime G v e : ℝ)|⁻¹ •
    (B.point e (D.near v e) - B.point e (terminalTime G v e))

theorem vector_ray (exactArcs : ExactArcs T) {v e} (h : Incident G e v) {x : ℝ}
    (hx : (B.chart exactArcs).φ (T.vertexPos v) = ((x,0) : Plane)) :
    LocalRay ((B.chart exactArcs).edge e) (terminalTime G v e) x (B.vector v e) := by
  have coord : B.point e (terminalTime G v e) = (x,0) := by
    apply OnePoint.coe_injective
    rw [← B.chart_apply exactArcs, terminal_pos P h, hx]
  exact ((B.near_neighbour v e).ray (B.chart_apply exactArcs e) coord).smul
    (D.factor_pos v e)

end Straightening
end Db666.D2Geometry
