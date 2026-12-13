import D2Reblock

/-!
# D2-01. Crossing signs under a change of linear blocks

At a crossing, both old and new blocks contain a common open interval.
Their oriented spans differ by a positive factor. For pairs without a
crossing, retain the original endpoints so the entire sign table agrees.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {D : PlanarDrawing P}

theorem CrossBlocks.reblock (C : CrossBlocks D) (E : ∀ e, Polyline (D.path e))
    (he : ∀ e f (hc : G.mustCross e f = true), ∃ b ∈ (E e).blocks,
      P.crossingParameter e f hc ∈ Ioo b.1 b.2) :
    ∃ K : CrossBlocks (D.reblock E), K.frames.sign = C.frames.sign := by
  have select : ∀ e f, ∃ b : I × I,
      (∀ hc : G.mustCross e f = true,
        b ∈ (E e).blocks ∧ P.crossingParameter e f hc ∈ Ioo b.1 b.2) ∧
      ∃ r : ℝ, 0 < r ∧ D.span e b = r • C.frames.ray e f := by
    intro e f
    by_cases hc : G.mustCross e f = true
    · obtain ⟨b, mem, inside⟩ := he e f hc
      refine ⟨b, fun _ => ⟨mem, inside⟩, ?_⟩
      exact ((D.poly e).linear _ (C.member e f hc)).parallel
        ((E e).linear b mem) (C.inside e f hc) inside
    · exact ⟨C.block e f, fun h => (hc h).elim, 1, zero_lt_one, (one_smul _ _).symm⟩
  choose block spec using select
  have factor (e f : Fin G.numEdges) : ∃ c : ℝ, 0 < c ∧
      det (D.span e (block e f)) (D.span f (block f e)) =
        c * det (C.frames.ray e f) (C.frames.ray f e) := by
    obtain ⟨r, hr, er⟩ := (spec e f).2
    obtain ⟨s, hs, es⟩ := (spec f e).2
    refine ⟨r * s, mul_pos hr hs, ?_⟩
    rw [er, es]
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have transverse (e f : Fin G.numEdges) (hc : G.mustCross e f = true) :
      det (D.span e (block e f)) (D.span f (block f e)) ≠ 0 := by
    obtain ⟨c, pos, eq⟩ := factor e f
    rw [eq]
    exact mul_ne_zero pos.ne' (C.frames.transverse e f hc)
  let K : CrossBlocks (D.reblock E) :=
    ⟨block, fun e f hc => ((spec e f).1 hc).1, fun e f hc => ((spec e f).1 hc).2, transverse⟩
  refine ⟨K, ?_⟩
  funext e f
  obtain ⟨c, pos, eq⟩ := factor e f
  change decide (0 < det (D.span e (block e f)) (D.span f (block f e))) = _
  apply Bool.eq_iff_iff.mpr
  rw [Frames.sign, decide_eq_true_eq, decide_eq_true_eq, eq, mul_pos_iff_of_pos_left pos]

end Db666.D2Geometry
