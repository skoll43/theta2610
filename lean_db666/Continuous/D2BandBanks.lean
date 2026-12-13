import D2BandReadings
import D2Branch

/-!
# D2-01. Crossing ports on metric bands of Θ(2,6,10)

For a boundary point, take any nearest parameter on the spine and
rescale it to the interval [-1,1]. Its half determines the cut arm.
The determinant against the directed arm tangent determines the bank.
Every nearest parameter gives the same code. The order comparisons below
concern projected coordinates and the finite encoder positions only.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

noncomputable section

def bandX (i : I) : ℝ := 2 * (i : ℝ) - 1

theorem bandX_strict : StrictMono bandX := by
  intro i j h
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left (show (i : ℝ) < j from h) zero_lt_two) _

def armRange (c : Cut theta2610SimpleGraph) (e : Fin theta2610SimpleGraph.numEdges) : Set ℝ :=
  if e = c.e1 then Ioo (-1) 0 else Ioo 0 1

def armBank (c : Cut theta2610SimpleGraph) (e : Fin theta2610SimpleGraph.numEdges) (left : Bool) : Fin 8 :=
  if e = c.e1 then (if left then 0 else 6) else (if left then 2 else 4)

variable {c : Cut theta2610SimpleGraph} {e : Fin theta2610SimpleGraph.numEdges}

private theorem bankIndex_of_arm {x : ℝ} (h : x ∈ armRange c e) (left : Bool) :
    bankIndex x left = armBank c e left := by
  by_cases first : e = c.e1
  · rw [armRange, ite_eq_left first] at h
    rw [bankIndex, armBank, ite_eq_left first, ite_eq_left h.2]
  · rw [armRange, ite_eq_right first] at h
    rw [bankIndex, armBank, ite_eq_right first, ite_eq_right h.1.not_gt]

theorem armBank_injective (c : Cut theta2610SimpleGraph) (e : Fin theta2610SimpleGraph.numEdges) :
    Function.Injective (armBank c e) := by
  intro l m eq
  by_cases h : e = c.e1 <;> cases l <;> cases m <;> simp [armBank, h] at eq ⊢

private theorem armRange_near (c : Cut theta2610SimpleGraph) (e : Fin theta2610SimpleGraph.numEdges)
    {t : I} (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1) :
    bandX ⁻¹' armRange c e ∈ 𝓝 (bandTime c e t) := by
  have cont : Continuous bandX := by unfold bandX; fun_prop
  apply cont.continuousAt.preimage_mem_nhds
  have op : IsOpen (armRange c e) := by unfold armRange; split <;> exact isOpen_Ioo
  apply op.mem_nhds
  let k : I := if e = c.e1 then 0 else 1
  let u := if bandForward c e then t else unitInterval.symm t
  have hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
    unfold u
    split
    · exact ht
    · rw [unitInterval.coe_symm_eq]
      constructor <;> linarith [ht.1, ht.2]
  change 2 * (((u : ℝ) + k) / 2) - 1 ∈ armRange c e
  by_cases h : e = c.e1
  · rw [armRange, ite_eq_left h, show k = 0 from ite_eq_left h]
    change -1 < 2 * (((u : ℝ) + 0) / 2) - 1 ∧ 2 * (((u : ℝ) + 0) / 2) - 1 < 0
    constructor <;> linarith [hu.1, hu.2]
  · rw [armRange, ite_eq_right h, show k = 1 from ite_eq_right h]
    change 0 < 2 * (((u : ℝ) + 1) / 2) - 1 ∧ 2 * (((u : ℝ) + 1) / 2) - 1 < 1
    constructor <;> linarith [hu.1, hu.2]

/-- The residual edge and the selected arm, in their stored orientations. -/
structure BandCrossing (c : Cut theta2610SimpleGraph) (e : Fin theta2610SimpleGraph.numEdges) where
  f : Edge
  residual : c.Residual f
  arm : e = c.e1 ∨ e = c.e2
  crosses : theta2610SimpleGraph.mustCross f e = true

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {C : CrossBlocks D} {r : ℝ} {fn : Assign}

namespace BandCrossing

instance : Finite (BandCrossing c e) := by
  apply Finite.of_injective (fun X : BandCrossing c e => X.f)
  rintro ⟨f, _, _, _⟩ ⟨g, _, _, _⟩ (h : f = g)
  subst g
  rfl

variable (X : BandCrossing c e)

theorem reverse : theta2610SimpleGraph.mustCross e X.f = true :=
  (theta2610SimpleGraph.mustCross_symm e X.f).trans X.crosses

def time (P : ParameterizedEdges T) := P.crossingParameter X.f e X.crosses

/-- False denotes the incoming parameter, true the outgoing parameter. -/
def Endpoint (D : PlanarDrawing P) (r : ℝ) (outgoing : Bool) (z : I) : Prop :=
  ∃ a b, Piece (D.band c ∘ P.edgePath X.f) r (X.time P) a b ∧
    z = if outgoing then b else a

def Projection (D : PlanarDrawing P) (r : ℝ) (z i : I) : Prop :=
  dist (D.path X.f z) (D.spine c i) = r

def tangent (C : CrossBlocks D) : Plane :=
  if bandForward c e then C.frames.ray e X.f else -C.frames.ray e X.f

/-- Geometric code. No Boolean assignment is used here. -/
def code (C : CrossBlocks D) (z i : I) : Fin 8 :=
  bankIndex (bandX i) (decide (0 < det (X.tangent C) (D.path X.f z - D.path X.f (X.time P))))

def Realizes (C : CrossBlocks D) (r : ℝ) (outgoing : Bool) (z : I) (k : Fin 8) : Prop :=
  X.Endpoint D r outgoing z ∧ ∃ i, X.Projection D r z i ∧ X.code C z i = k

def left (fn : Assign) (outgoing : Bool) : Bool :=
  D2Intervals.queryBank outgoing ((sgnAlong X.f e (bandForward c e)).eval fn)

def rank (C : CrossBlocks D) : Fin 18 :=
  rankAlong (P.toCrossingPattern C.frames.sign C.frames.antisymm) e
    (bandForward c e) X.f X.reverse

def position (C : CrossBlocks D) (fn : Assign) (outgoing : Bool) : Fin (8 * 18) :=
  D2Intervals.position (if e = c.e1 then .e1 else .e2)
    ⟨some (X.left fn outgoing), X.rank C⟩

theorem opposite (fn : Assign) :
    armBank c e (X.left fn false) ≠ armBank c e (X.left fn true) := by
  exact (armBank_injective c e).ne (by simp [left, D2Intervals.queryBank])

theorem endpoint_unique {outgoing : Bool} {z w : I}
    (hz : X.Endpoint D r outgoing z) (hw : X.Endpoint D r outgoing w) : z = w := by
  obtain ⟨a, b, p, rfl⟩ := hz
  obtain ⟨l, d, q, rfl⟩ := hw
  obtain ⟨rfl, rfl⟩ := p.unique q
  rfl

theorem endpoint_mem {outgoing : Bool} {z : I} (hz : X.Endpoint D r outgoing z) :
    ∃ a b, Piece (D.band c ∘ P.edgePath X.f) r (X.time P) a b ∧ z ∈ Icc a b := by
  obtain ⟨a, b, p, rfl⟩ := hz
  exact ⟨a, b, p, by split; exact right_mem_Icc.mpr p.lt.le; exact left_mem_Icc.mpr p.lt.le⟩

end BandCrossing

namespace CrossBlocks

def bandPrimary (C : CrossBlocks D) : Assign :=
  primaryAssign (P.toCrossingPattern C.frames.sign C.frames.antisymm)

structure BandBanks (C : CrossBlocks D) (c : Cut theta2610SimpleGraph) (r : ℝ) : Prop where
  direct : D.DirectBand c r
  signs : C.BandSigns c r
  orders : D.BandOrderReadings c C.frames r
  projects : ∀ e (X : BandCrossing c e) out z i, X.Endpoint D r out z →
    X.Projection D r z i → bandX i ∈ armRange c e

theorem band_banks (C : CrossBlocks D) (exactArcs : ExactArcs T)
    (c : Cut theta2610SimpleGraph) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), C.BandBanks c r := by
  have all := eventually_all.mpr fun e => eventually_all.mpr fun X : BandCrossing c e =>
    D.band_projects exactArcs X.residual (D.spine_crossing X.arm X.crosses X.reverse)
      (armRange_near c e (P.crossingParameter_interior e X.f X.reverse))
  filter_upwards [D.direct_band exactArcs c, C.band_signs exactArcs c,
    D.band_ordAlong exactArcs c C.frames, all] with r direct signs orders projects
  refine ⟨direct, signs, orders, ?_⟩
  intro e X out z i hz hi
  obtain ⟨a, b, p, mem⟩ := X.endpoint_mem hz
  exact projects e X a b p z mem i (le_of_eq hi)

theorem all_band_banks (C : CrossBlocks D) (exactArcs : ExactArcs T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r, 0 < r → r ≤ δ → ∀ c, C.BandBanks c r := by
  let _ := finite_cuts theta2610SimpleGraph
  obtain ⟨δ, pos, holds⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (eventually_all.mpr (C.band_banks exactArcs))
  exact ⟨δ, pos, fun _ hr le => holds ⟨hr, le⟩⟩

namespace BandBanks

variable (B : C.BandBanks c r)
include B

/-- Every closest parameter of the port gives the same literal reading.
The two endpoints lie on the actual common boundary. -/
theorem read (keep : Agrees 1939 C.bandPrimary fn) (X : BandCrossing c e)
    {out : Bool} {z : I} (hz : X.Endpoint D r out z) :
    P.edgePath X.f z ∈ frontier {p | D.band c p ≤ r} ∩ frontier {p | r ≤ D.band c p} ∧
    (∃ i, X.Projection D r z i) ∧
    ∀ i, X.Projection D r z i → X.code C z i = armBank c e (X.left fn out) := by
  obtain ⟨a, b, p, _, _, ea, eb, signs⟩ :=
    B.signs X.f e X.residual X.arm X.crosses (bandForward c e)
  have eq : z = if out then b else a := X.endpoint_unique hz ⟨a, b, p, rfl⟩
  have level : D.band c (P.edgePath X.f z) = r := by
    rw [eq]
    split <;> assumption
  have side : 0 < det (X.tangent C) (D.path X.f z - D.path X.f (X.time P)) ↔
      X.left fn out = true := by
    rw [eq]
    cases out
    · exact (signs fn keep).1
    · exact (signs fn keep).2
  have both := B.direct.port level
  refine ⟨both.1, both.2, fun i hi => ?_⟩
  rw [BandCrossing.code, bankIndex_of_arm (B.projects e X out z i hz hi)]
  apply congrArg (armBank c e)
  rwa [Bool.eq_iff_iff, decide_eq_true_eq]

/-- The endpoint parameter and its code are unique, even when the
distance minimizer is not unique. -/
theorem unique (X : BandCrossing c e) (out : Bool) :
    ∃! pair : I × Fin 8, X.Realizes C r out pair.1 pair.2 := by
  obtain ⟨a, b, p, _⟩ := B.signs X.f e X.residual X.arm X.crosses (bandForward c e)
  let z := if out then b else a
  have endpoint : X.Endpoint D r out z := ⟨a, b, p, rfl⟩
  have keep : Agrees 1939 C.bandPrimary C.bandPrimary := fun _ _ => rfl
  obtain ⟨_, ⟨i, hi⟩, valid⟩ := B.read keep X endpoint
  refine ⟨(z, armBank c e (X.left C.bandPrimary out)),
    ⟨endpoint, i, hi, valid i hi⟩, ?_⟩
  rintro ⟨w, k⟩ ⟨hw, j, hj, eq⟩
  exact Prod.ext (X.endpoint_unique hw endpoint) (eq.symm.trans ((B.read keep X hw).2.2 j hj))

omit B in
private theorem slot_lt {x y : Bool} {i j : Fin 18}
    (same : armBank c e x = armBank c e y) :
    D2Intervals.position (if e = c.e1 then .e1 else .e2) ⟨some x, i⟩ <
        D2Intervals.position (if e = c.e1 then .e1 else .e2) ⟨some y, j⟩ ↔
      (if armBank c e x = 0 ∨ armBank c e x = 2 then i < j else j < i) := by
  obtain rfl := armBank_injective c e same
  by_cases first : e = c.e1 <;> cases x <;> simp [armBank, D2Intervals.position, first] <;> omega

/-- On codes 0 and 2 the finite slots increase with projected abscissa.
On codes 4 and 6 they decrease. This comparison holds for all pairs of
nearest parameters and for all extensions of the primary assignment. -/
theorem compare (keep : Agrees 1939 C.bandPrimary fn) (X Y : BandCrossing c e)
    (ne : X.f ≠ Y.f) {out out' : Bool} {z w i j : I}
    (hz : X.Endpoint D r out z) (hw : Y.Endpoint D r out' w)
    (hi : X.Projection D r z i) (hj : Y.Projection D r w j) :
    bandX i ≠ bandX j ∧
    (bandX i < bandX j ↔ (ordAlong e (bandForward c e) X.f Y.f).eval fn = true) ∧
    (bandX i < bandX j ↔ X.rank C < Y.rank C) ∧
    (X.code C z i = Y.code C w j →
      (X.position C fn out < Y.position C fn out' ↔
        if X.code C z i = 0 ∨ X.code C z i = 2 then bandX i < bandX j else bandX j < bandX i)) := by
  obtain ⟨a, b, p, ha⟩ := X.endpoint_mem hz
  obtain ⟨l, d, q, hl⟩ := Y.endpoint_mem hw
  obtain ⟨ij, readOrder⟩ := B.orders e X.f Y.f X.residual Y.residual X.arm ne
    X.crosses Y.crosses a b l d p q z ha w hl i j (le_of_eq hi) (le_of_eq hj)
  have distinct := bandX_strict.injective.ne ij
  have ord := bandX_strict.lt_iff_lt.trans (readOrder fn keep)
  have ranks : bandX i < bandX j ↔ X.rank C < Y.rank C := by
    rw [ord, ordAlong_rank keep _ X.reverse Y.reverse ne, decide_eq_true_eq]
    rfl
  have rev : bandX j < bandX i ↔ Y.rank C < X.rank C := by
    have diff : X.rank C ≠ Y.rank C :=
      rankAlong_ne _ _ X.reverse Y.reverse ne
    rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, ranks,
      or_iff_left distinct, or_iff_left diff]
  refine ⟨distinct, ord, ranks, ?_⟩
  rw [(B.read keep X hz).2.2 i hi, (B.read keep Y hw).2.2 j hj]
  intro same
  unfold BandCrossing.position
  rw [slot_lt same, ranks, rev]

end BandBanks

end CrossBlocks

/-- Compare the third branch of a tripod with the two opposite rays of
its spine. The determinant uses the increasing spine direction first. -/
theorem cycle_opposite_iff (u v : Plane) : CycleCW (-u) v u ↔ 0 < det u v := by
  have back : det (-u) v = -det u v := by simp [det]; ring
  have opp : det u (-u) = 0 := by simp [det]; ring
  rw [CycleCW, back, opp, det_swap v u]
  simp

private theorem time_compare (c : Cut theta2610SimpleGraph)
    (e : Fin theta2610SimpleGraph.numEdges) (x y : I) :
    bandTime c e x < bandTime c e y ↔ if bandForward c e then x < y else y < x := by
  let k : I := if e = c.e1 then 0 else 1
  let u (i : I) := if bandForward c e then i else unitInterval.symm i
  change ((u x : ℝ) + k) / 2 < ((u y : ℝ) + k) / 2 ↔ _
  rw [div_lt_div_iff_of_pos_right zero_lt_two, add_lt_add_iff_right]
  change u x < u y ↔ _
  cases h : bandForward c e <;> simp [u, h]

private theorem time_image (c : Cut theta2610SimpleGraph)
    (e : Fin theta2610SimpleGraph.numEdges) {a b t : I} (ht : t ∈ Ioo a b) :
    bandTime c e '' Icc a b ∈ 𝓝 (bandTime c e t) := by
  have cont : Continuous (bandTime c e) := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    let k : I := if e = c.e1 then 0 else 1
    let u (i : I) := if bandForward c e then i else unitInterval.symm i
    have hu : Continuous u := by
      cases h : bandForward c e <;> simp only [u, h, ite_true, Bool.false_eq_true, ite_false]
      · exact unitInterval.continuous_symm
      · exact continuous_id
    change Continuous (fun i => ((u i : ℝ) + k) / 2)
    fun_prop
  have le := (ht.1.trans ht.2).le
  cases h : bandForward c e
  · have ht' : bandTime c e b < bandTime c e t := by simpa [time_compare, h] using ht.2
    have ha' : bandTime c e t < bandTime c e a := by simpa [time_compare, h] using ht.1
    exact mem_of_superset (Icc_mem_nhds ht' ha') (intermediate_value_Icc' le cont.continuousOn)
  · have ha' : bandTime c e a < bandTime c e t := by simpa [time_compare, h] using ht.1
    have ht' : bandTime c e t < bandTime c e b := by simpa [time_compare, h] using ht.2
    exact mem_of_superset (Icc_mem_nhds ha' ht') (intermediate_value_Icc le cont.continuousOn)

private theorem block_rays (C : CrossBlocks D) {f g : Edge}
    (hc : theta2610SimpleGraph.mustCross f g = true) {z : I}
    (hz : z ∈ Icc (C.block f g).1 (C.block f g).2) :
    let t := P.crossingParameter f g hc
    (z < t → ∃ s : ℝ, 0 < s ∧ D.path f z - D.path f t = s • (-C.frames.ray f g)) ∧
    (t < z → ∃ s : ℝ, 0 < s ∧ D.path f z - D.path f t = s • C.frames.ray f g) := by
  intro t
  have ht := C.inside f g hc
  let den := ((C.block f g).2 : ℝ) - (C.block f g).1
  have pos : 0 < den := sub_pos.mpr (ht.1.trans ht.2)
  have diff : D.path f z - D.path f t = (((z : ℝ) - t) / den) • C.frames.ray f g := by
    have line := (D.poly f).linear _ (C.member f g hc)
    rw [line.slope (ht.1.trans ht.2) hz (Ioo_subset_Icc_self ht), add_sub_cancel_left]
    rfl
  constructor
  · intro lt
    refine ⟨-(((z : ℝ) - t) / den), neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr lt) pos), ?_⟩
    rwa [neg_smul_neg]
  · exact fun lt => ⟨_, div_pos (sub_pos.mpr lt) pos, diff⟩

namespace BandCrossing

variable (X : BandCrossing c e)

def spineTime (P : ParameterizedEdges T) : I :=
  bandTime c e (P.crossingParameter e X.f X.reverse)

theorem center (D : PlanarDrawing P) :
    D.path X.f (X.time P) = D.spine c (X.spineTime P) :=
  D.spine_crossing X.arm X.crosses X.reverse

private theorem spine_rays (C : CrossBlocks D) :
    ∀ᶠ z in 𝓝 (X.spineTime P),
      (z < X.spineTime P → ∃ s : ℝ, 0 < s ∧
        D.spine c z - D.spine c (X.spineTime P) = s • (-X.tangent C)) ∧
      (X.spineTime P < z → ∃ s : ℝ, 0 < s ∧
        D.spine c z - D.spine c (X.spineTime P) = s • X.tangent C) := by
  filter_upwards [time_image c e (C.inside e X.f X.reverse)] with z hz
  obtain ⟨u, hu, rfl⟩ := hz
  have rays := block_rays C X.reverse hu
  unfold spineTime tangent
  rw [time_compare, time_compare, D.spine_arm X.arm, D.spine_arm X.arm]
  cases h : bandForward c e
  · simpa using And.intro rays.2 rays.1
  · simpa using rays

theorem spine_left (C : CrossBlocks D) {j : I} (h : j < X.spineTime P) :
    StartsToward (D.spine c) (X.spineTime P) j (-X.tangent C) := by
  filter_upwards [X.spine_rays C] with z rays hz ne
  rw [uIcc_of_ge h.le] at hz
  exact rays.1 (hz.2.lt_of_ne ne)

theorem spine_right (C : CrossBlocks D) {j : I} (h : X.spineTime P < j) :
    StartsToward (D.spine c) (X.spineTime P) j (X.tangent C) := by
  filter_upwards [X.spine_rays C] with z rays hz ne
  rw [uIcc_of_le h.le] at hz
  exact rays.2 (hz.1.lt_of_ne ne.symm)

theorem residual_left (C : CrossBlocks D) {j : I} (h : j < X.time P) :
    StartsToward (D.path X.f) (X.time P) j (-C.frames.ray X.f e) := by
  have ht := C.inside X.f e X.crosses
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with z hz mem ne
  rw [uIcc_of_ge h.le] at mem
  exact (block_rays C X.crosses hz).1 (mem.2.lt_of_ne ne)

theorem residual_right (C : CrossBlocks D) {j : I} (h : X.time P < j) :
    StartsToward (D.path X.f) (X.time P) j (C.frames.ray X.f e) := by
  have ht := C.inside X.f e X.crosses
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with z hz mem ne
  rw [uIcc_of_le h.le] at mem
  exact (block_rays C X.crosses hz).2 (mem.1.lt_of_ne ne.symm)

/-- The local cyclic comparison of the three outgoing directions is
exactly the side encoded by the sign literal, with a flip on departure. -/
theorem cycle_iff (C : CrossBlocks D) (keep : Agrees 1939 C.bandPrimary fn) (out : Bool) :
    CycleCW (-X.tangent C) (if out then C.frames.ray X.f e else -C.frames.ray X.f e)
      (X.tangent C) ↔ X.left fn out = true := by
  have negL (u v : Plane) : det (-u) v = -det u v := by simp [det]; ring
  have negR (u v : Plane) : det u (-v) = -det u v := by simp [det]; ring
  rw [cycle_opposite_iff, left, sgnAlong_eval keep _ X.reverse]
  change _ ↔ D2Intervals.queryBank out
    (along (bandForward c e) (C.frames.sign X.f e)) = true
  unfold tangent Frames.sign
  cases h : bandForward c e <;> cases out <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, negL, negR, neg_neg,
      det_swap (C.frames.ray e X.f) (C.frames.ray X.f e)] <;>
    rcases lt_or_gt_of_ne (C.frames.transverse X.f e X.crosses) with lt | lt <;>
      simp [D2Intervals.queryBank, along, lt, lt.not_gt]

end BandCrossing
end
end Db666.D2Geometry
