import D2PolygonCross

/-!
# Affine crossing germs give transverse blocks

A crossing can fall on a subdivision node even when both edge maps
are affine near it. Enlarge the cover by one short interval spanning
each crossing. Parallel spans would produce another common point in
the two images, contradicting uniqueness of the intersection.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane D2Incidence ContinuousCrossingOrder

private theorem parallel_factor {p q : Plane} (hp : p ≠ 0) (zero : det p q = 0) :
    ∃ k : ℝ, q = k • p := by
  rw [det, sub_eq_zero] at zero
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := fun h => hp (Prod.ext hx h)
    have hq : q.1 = 0 := (mul_eq_zero_iff_left hy).mp (by rw [← zero, hx, zero_mul])
    exact ⟨q.2 / p.2, Prod.ext (by simp [hx, hq]) (div_mul_cancel₀ _ hy).symm⟩
  · refine ⟨q.1 / p.1, Prod.ext (div_mul_cancel₀ _ hx).symm ?_⟩
    rw [Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hx,
      mul_comm, zero, mul_comm]

private theorem small_shifts {f : I → Plane} {a b x : I}
    (line : LinearOn f a b) (inside : x ∈ Ioo a b) (k : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), f x + (δ * k) • (f b - f a) ∈ range f := by
  let shift (δ : ℝ) := (x : ℝ) + δ * k * ((b : ℝ) - a)
  have ct : Continuous shift := by unfold shift; fun_prop
  have near : Tendsto shift (𝓝[>] (0 : ℝ)) (𝓝 (x : ℝ)) := by
    simpa [shift] using (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have mem : Icc (a : ℝ) (b : ℝ) ∈ 𝓝 (x : ℝ) := Icc_mem_nhds inside.1 inside.2
  filter_upwards [near mem] with δ hδ
  have bounds : shift δ ∈ Icc (a : ℝ) (b : ℝ) := hδ
  let y : I := ⟨shift δ, a.2.1.trans bounds.1, bounds.2.trans b.2.2⟩
  have ab := inside.1.trans inside.2
  have den : (b : ℝ) - a ≠ 0 := (sub_pos.mpr (show (a : ℝ) < b from ab)).ne'
  refine ⟨y, ?_⟩
  rw [line.slope ab (z := y) ⟨bounds.1, bounds.2⟩ (Ioo_subset_Icc_self inside),
    show (y : ℝ) = (x : ℝ) + δ * k * ((b : ℝ) - a) from rfl,
    add_sub_cancel_left, mul_div_cancel_right₀ _ den]

private theorem spans_transverse {f g : I → Plane} {a b l d x y : I}
    (left : LinearOn f a b) (right : LinearOn g l d) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo l d)
    (hf : Function.Injective f) (hg : Function.Injective g) (hit : f x = g y)
    (only : ∀ u v, f u = g v → g v = g y) : det (f b - f a) (g d - g l) ≠ 0 := by
  intro zero
  have first := sub_ne_zero.mpr (hf.ne (hx.1.trans hx.2).ne')
  have second := sub_ne_zero.mpr (hg.ne (hy.1.trans hy.2).ne')
  obtain ⟨k, eq⟩ := parallel_factor first zero
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, ⟨u, hu⟩, v, hv⟩ :=
    (pos.and ((small_shifts left hx k).and (small_shifts right hy 1))).exists
  rw [mul_one] at hv
  have meet : f u = g v := by rw [hu, hv, hit, eq, smul_smul]
  exact smul_ne_zero hδ.ne' second (add_eq_left.mp (hv.symm.trans (only u v meet)))

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T}

def FlatCrossings (P : ParameterizedEdges T) (f : Fin G.numEdges → I → Plane) : Prop :=
  ∀ e d (hc : G.mustCross e d = true), ∃ p v : Plane,
    ∀ᶠ z in 𝓝 (P.crossingParameter e d hc),
      f e z = (p.1 + (z : ℝ) * v.1, p.2 + (z : ℝ) * v.2)

private theorem crossing_span (D : PlanarDrawing P) (exactArcs : ExactArcs T)
    {e d : Fin G.numEdges} (hc : G.mustCross e d = true) (hd : G.mustCross d e = true)
    {a b l w : I} (left : LinearOn (D.path e) a b) (right : LinearOn (D.path d) l w)
    (hx : P.crossingParameter e d hc ∈ Ioo a b) (hy : P.crossingParameter d e hd ∈ Ioo l w) :
    det (D.span e (a,b)) (D.span d (l,w)) ≠ 0 := by
  have coords {i j : Fin G.numEdges} {s t : I} :
      D.path i s = D.path j t ↔ P.edgePath i s = P.edgePath j t := by
    rw [← D.ψ.injective.eq_iff, D.realize, D.realize, OnePoint.coe_injective.eq_iff]
  have inj (i) : Function.Injective (D.path i) :=
    fun _ _ eq => P.injective i (coords.mp eq)
  obtain ⟨p, _, only⟩ := independent_intersection T hc
  have one := S.transverse_in_interior _ _ _ (P.crossingParameter_spec e d hc)
  have two := S.transverse_in_interior _ _ _ (P.crossingParameter_spec d e hd)
  have xp := (only _).mp ⟨.inr (.inr one.1), .inr (.inr one.2)⟩
  have yp := (only _).mp ⟨.inr (.inr two.2), .inr (.inr two.1)⟩
  refine spans_transverse left right hx hy (inj e) (inj d)
    (coords.mpr (xp.trans yp.symm)) ?_
  intro u v eq
  have vp := (only _).mp ⟨(range_iff P exactArcs e _).mp ⟨u, coords.mp eq⟩,
    (range_iff P exactArcs d _).mp ⟨v, rfl⟩⟩
  exact coords.mpr (vp.trans yp.symm)

private theorem select_block (D : PlanarDrawing P) (h : FlatCrossings P D.path)
    (e d : Fin G.numEdges) : ∃ u : I × I, LinearOn (D.path e) u.1 u.2 ∧
      ∀ hc : G.mustCross e d = true, P.crossingParameter e d hc ∈ Ioo u.1 u.2 := by
  by_cases hc : G.mustCross e d = true
  · let t := P.crossingParameter e d hc
    have mid : 0 < t ∧ t < 1 := P.crossingParameter_interior e d hc
    obtain ⟨p, v, germ⟩ := h e d hc
    obtain ⟨l, lt, left⟩ := exists_Ioc_subset_of_mem_nhds germ ⟨0, mid.1⟩
    obtain ⟨u, tu, right⟩ := exists_Ico_subset_of_mem_nhds germ ⟨1, mid.2⟩
    obtain ⟨a, la, at'⟩ := exists_between lt
    obtain ⟨b, tb, bu⟩ := exists_between tu
    refine ⟨(a,b), ⟨p, v, ?_⟩, fun _ => ⟨at', tb⟩⟩
    intro z hz
    rcases le_total z t with lo | hi
    · exact left ⟨la.trans_le hz.1, lo⟩
    · exact right ⟨hi, hz.2.trans_lt bu⟩
  · obtain ⟨u, hu, _⟩ := (D.poly e).startBlock
    exact ⟨u, (D.poly e).linear u hu, fun h' => (hc h').elim⟩

/-- Only the finite affine covers are changed. The plane chart and each
parametrized path remain exactly the same. -/
theorem cross_blocks_of_flat (D : PlanarDrawing P) (h : FlatCrossings P D.path)
    (exactArcs : ExactArcs T) :
    ∃ D' : PlanarDrawing P, D'.path = D.path ∧ D'.ψ = D.ψ ∧ Nonempty (CrossBlocks D') := by
  choose block spec using select_block D h
  let cover (e : Fin G.numEdges) : Polyline (D.path e) :=
    { blocks := (D.poly e).blocks ∪ Finset.univ.image (block e)
      cover := by
        intro t
        obtain ⟨u, hu, mem⟩ := (D.poly e).cover t
        exact ⟨u, Finset.mem_union_left _ hu, mem⟩
      linear := by
        intro u hu
        rcases Finset.mem_union.mp hu with old | added
        · exact (D.poly e).linear u old
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp added
        exact (spec e d).1 }
  let D' : PlanarDrawing P := {D with poly := cover}
  refine ⟨D', rfl, rfl, ⟨⟨block, ?_, fun e d => (spec e d).2, ?_⟩⟩⟩
  · intro e d _
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩)
  · intro e d hc
    have hd := (G.mustCross_symm d e).trans hc
    exact crossing_span D exactArcs hc hd (spec e d).1 (spec d e).1
      ((spec e d).2 hc) ((spec d e).2 hd)

end Db666.D2Geometry
