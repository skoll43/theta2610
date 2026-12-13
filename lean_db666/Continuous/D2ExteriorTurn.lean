import D2ReciprocalTurn

/-!
# D2-06. Tripods exterior to a square

Deform complex inversion to conjugation divided by the squared maximum
norm. Every intermediate denominator is positive off zero, homogeneous
of degree two and unchanged by conjugation. Thus the deformation stays
injective on all three arms. The final map sends the exterior into a
square and reverses the circular order of its boundary.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

noncomputable section

namespace Exterior

private def mirror (p : Plane) : Plane := (p.1, -p.2)

private theorem norm_mirror (p : Plane) : ‖mirror p‖ = ‖p‖ := by
  simp [mirror, Prod.norm_def]

private theorem mirror_scale (p : Plane) (a : ℝ) :
    mirror (a • mirror p) = a • p := by
  ext <;> simp [mirror]

private def weight (s : I) (p : Plane) : ℝ :=
  (1 - (s : ℝ)) * (p.1 ^ 2 + p.2 ^ 2) + (s : ℝ) * ‖p‖ ^ 2

private theorem weight_pos (s : I) {p : Plane} (ne : p ≠ 0) : 0 < weight s p := by
  have sq : 0 < p.1 ^ 2 + p.2 ^ 2 := by
    have nz : planeZ p ≠ 0 :=
      fun h => ne (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
    simpa only [Complex.normSq_apply, planeZ, pow_two] using Complex.normSq_pos.mpr nz
  have pos := norm_pos_iff.mpr ne
  rcases s.2.1.eq_or_lt with zero | lt
  · simpa [weight, ← zero] using sq
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.2.2) sq.le)
    (mul_pos lt (pow_pos pos 2))

private theorem weight_scale (s : I) (p : Plane) (a : ℝ) :
    weight s (a • mirror p) = a ^ 2 * weight s p := by
  rw [weight, norm_smul, norm_mirror, Real.norm_eq_abs, mul_pow, sq_abs, weight]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mirror]
  ring

private def move (s : I) (p : Plane) : Plane := (weight s p)⁻¹ • mirror p

private theorem involution (s : I) : Function.Involutive (move s) := by
  intro p
  by_cases zero : p = 0
  · have fixed : move s 0 = 0 := by simp [move, mirror, Prod.smul_mk]
    rw [zero, fixed, fixed]
  have ne := (weight_pos s zero).ne'
  rw [move, move, weight_scale, mirror_scale, sq, mul_assoc, inv_mul_cancel₀ ne, mul_one,
    inv_inv, smul_smul, mul_inv_cancel₀ ne, one_smul]

private theorem start : move 0 = recipZ := by
  ext p <;> simp [move, weight, mirror, recipZ, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply, planeZ, pow_two, div_eq_mul_inv, mul_comm]

private theorem norm_end (p : Plane) : ‖move 1 p‖ = ‖p‖⁻¹ := by
  have eq : move 1 p = invert (mirror p) := by
    simp [move, weight, invert, norm_mirror, inv_pow]
  rw [eq, norm_invert, norm_mirror]

private theorem det_end {p q : Plane} (np : p ≠ 0) (nq : q ≠ 0) :
    det (move 1 p) (move 1 q) < 0 ↔ det q p < 0 := by
  have eq : det (move 1 p) (move 1 q) =
      (weight 1 p)⁻¹ * (weight 1 q)⁻¹ * det q p := by
    simp only [det, move, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mirror]
    ring
  rw [eq]
  exact (verticalScale_sign _ (mul_pos (inv_pos.mpr (weight_pos 1 np))
    (inv_pos.mpr (weight_pos 1 nq))) _).2.2

private theorem reversed {p q w : Plane} (np : p ≠ 0) (nq : q ≠ 0) (nw : w ≠ 0) :
    CycleCW (move 1 p) (move 1 q) (move 1 w) ↔ CycleCW p w q := by
  rw [CycleCW, CycleCW, det_end np nq, det_end nq nw, det_end nw np]
  tauto

private theorem continuous_move {k : I → Plane} (c : Continuous k) (nz : ∀ t, k t ≠ 0) :
    Continuous (Function.uncurry (fun s => move s ∘ k)) := by
  have wt : Continuous (fun x : I × I => weight x.1 (k x.2)) := by
    unfold weight
    fun_prop
  have ref : Continuous (fun x : I × I => mirror (k x.2)) := by
    unfold mirror
    fun_prop
  exact (wt.inv₀ (fun x => (weight_pos _ (nz x.2)).ne')).smul ref

/-- The maximum-norm inversion followed by a reflection preserves all
tripod turns off the origin, including those on non-polygonal arms. -/
theorem reflected_inversion {f g h : I → Plane} (a : Tripod f g h)
    (nf : ∀ t, f t ≠ 0) (ng : ∀ t, g t ≠ 0) (nh : ∀ t, h t ≠ 0) :
    let L := fun p : Plane => ((invert p).1, -(invert p).2)
    ∃ b : Tripod (L ∘ f) (L ∘ g) (L ∘ h), b.turn = a.turn := by
  have cf := continuous_move a.first nf
  have cg := continuous_move a.second ng
  have ch := continuous_move a.third nh
  have tr (s : I) : Tripod (move s ∘ f) (move s ∘ g) (move s ∘ h) :=
    ⟨cf.uncurry_left s, cg.uncurry_left s, ch.uncurry_left s,
      a.fg.map (involution s).injective, a.gh.map (involution s).injective,
      a.hf.map (involution s).injective⟩
  have endmap : (fun p : Plane => ((invert p).1, -(invert p).2)) = move 1 := by
    ext p <;> simp [move, weight, invert, mirror, inv_pow, Prod.smul_mk]
  dsimp only
  rw [endmap]
  refine ⟨tr 1, (Tripod.turn_invariant cf cg ch tr).symm.trans ?_⟩
  suffices ∀ b : Tripod (move 0 ∘ f) (move 0 ∘ g) (move 0 ∘ h), b.turn = a.turn from this _
  rw [start]
  exact a.recip_turn nf ng nh

private theorem recip_order {f g h : I → Plane} (a : Tripod f g h) {r : ℝ} (pos : 0 < r)
    (of' : ∀ t, r ≤ ‖f t‖) (og : ∀ t, r ≤ ‖g t‖) (oh : ∀ t, r ≤ ‖h t‖)
    (ef : ‖f 1‖ = r) (eg : ‖g 1‖ = r) (eh : ‖h 1‖ = r) :
    ∃ b : Tripod (recipZ ∘ f) (recipZ ∘ g) (recipZ ∘ h),
      0 < b.turn ↔ CycleCW (f 1) (h 1) (g 1) := by
  have nz {k : I → Plane} (outside : ∀ t, r ≤ ‖k t‖) (t : I) : k t ≠ 0 :=
    norm_pos_iff.mp (pos.trans_le (outside t))
  have cf := continuous_move a.first (nz of')
  have cg := continuous_move a.second (nz og)
  have ch := continuous_move a.third (nz oh)
  have tr (s : I) : Tripod (move s ∘ f) (move s ∘ g) (move s ∘ h) :=
    ⟨cf.uncurry_left s, cg.uncurry_left s, ch.uncurry_left s,
      a.fg.map (involution s).injective, a.gh.map (involution s).injective,
      a.hf.map (involution s).injective⟩
  have bound {k : I → Plane} (outside : ∀ t, r ≤ ‖k t‖) (t : I) :
      ‖(move 1 ∘ k) t‖ ≤ r⁻¹ := by
    rw [Function.comp_apply, norm_end]
    exact inv_anti₀ pos (outside t)
  have tip {k : I → Plane} (eq : ‖k 1‖ = r) : ‖(move 1 ∘ k) 1‖ = r⁻¹ := by
    rw [Function.comp_apply, norm_end, eq]
  rw [← start]
  refine ⟨tr 0, ?_⟩
  rw [Tripod.turn_invariant cf cg ch tr,
    (tr 1).square_turn (inv_pos.mpr pos) (bound of') (bound og) (bound oh)
      (tip ef) (tip eg) (tip eh)]
  exact reversed (nz of' 1) (nz og 1) (nz oh 1)

end Exterior

variable {f g h : I → Plane}

/-- An exterior tripod reads its tips in the reversed cyclic order.
Its arms may touch the boundary elsewhere. -/
theorem Tripod.exterior_turn (a : Tripod f g h) {r : ℝ} (pos : 0 < r)
    (of' : ∀ t, r ≤ ‖f t‖) (og : ∀ t, r ≤ ‖g t‖) (oh : ∀ t, r ≤ ‖h t‖)
    (ef : ‖f 1‖ = r) (eg : ‖g 1‖ = r) (eh : ‖h 1‖ = r) :
    0 < a.turn ↔ CycleCW (f 1) (h 1) (g 1) := by
  obtain ⟨b, order⟩ := Exterior.recip_order a pos of' og oh ef eg eh
  have nz {k : I → Plane} (outside : ∀ t, r ≤ ‖k t‖) (t : I) : k t ≠ 0 :=
    norm_pos_iff.mp (pos.trans_le (outside t))
  rw [← a.recip_turn (nz of') (nz og) (nz oh) b]
  exact order

open D2Incidence ContinuousCrossingOrder

namespace BandChart

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {D : PlanarDrawing P} {r : ℝ}
variable (A : BandChart D c r)

theorem exterior_turn (a : Tripod f g h)
    (of' : ∀ t, r ≤ tubeHeight (range (D.spine c)) (f t))
    (og : ∀ t, r ≤ tubeHeight (range (D.spine c)) (g t))
    (oh : ∀ t, r ≤ tubeHeight (range (D.spine c)) (h t))
    (ef : tubeHeight (range (D.spine c)) (f 1) = r)
    (eg : tubeHeight (range (D.spine c)) (g 1) = r)
    (eh : tubeHeight (range (D.spine c)) (h 1) = r) :
    0 < a.turn ↔ A.cw (f 1) (h 1) (g 1) := by
  have exterior {p : Plane} (out : r ≤ tubeHeight (range (D.spine c)) p) :
      r ≤ ‖A.H.symm p‖ := by
    apply le_of_not_gt
    intro lt
    exact lt.ne ((A.boundary p).mpr (le_antisymm ((A.inBand p).mp lt.le) out))
  rw [← a.inverse_turn A.iso]
  exact (a.map A.H.symm).exterior_turn A.pos
    (fun t => exterior (of' t)) (fun t => exterior (og t)) (fun t => exterior (oh t))
    ((A.boundary _).mpr ef) ((A.boundary _).mpr eg) ((A.boundary _).mpr eh)

/-- At the root of an exterior tripod the local clockwise order is the
reverse of the marked boundary order. -/
theorem exterior_cw {p q w : Plane} (a : Tripod f g h)
    (of' : ∀ t, r ≤ tubeHeight (range (D.spine c)) (f t))
    (og : ∀ t, r ≤ tubeHeight (range (D.spine c)) (g t))
    (oh : ∀ t, r ≤ tubeHeight (range (D.spine c)) (h t))
    (ef : tubeHeight (range (D.spine c)) (f 1) = r)
    (eg : tubeHeight (range (D.spine c)) (g 1) = r)
    (eh : tubeHeight (range (D.spine c)) (h 1) = r)
    (df : StartsToward f 0 1 p) (dg : StartsToward g 0 1 q) (dh : StartsToward h 0 1 w) :
    A.cw (f 1) (h 1) (g 1) ↔ CycleCW p q w :=
  (A.exterior_turn a of' og oh ef eg eh).symm.trans (a.germ_turn df dg dh)

end BandChart
end
end Db666.D2Geometry
