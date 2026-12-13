import R3SideTest
import R3Corners

/-!
# A neighborhood of the open sides

The model's supporting lines can leave the closed face only at the
corners. The same local statement for an actual edge follows by removing
the compact image of the complement of its open side interval.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Template

private theorem near_segment {f : I → Plane} (cf : Continuous f) (fi : Function.Injective f)
    {a b : I} {p : Plane}
    (hit : p ∈ range f → p ∈ range (f ∘ chordTime a b))
    (first : p ≠ (f ∘ chordTime a b) 0) (last : p ≠ (f ∘ chordTime a b) 1) :
    ∀ᶠ q in 𝓝 p, q ∈ range f → q ∈ range (f ∘ chordTime a b) := by
  rw [Function.comp_apply, chordTime_zero] at first
  rw [Function.comp_apply, chordTime_one] at last
  rw [range_comp, chordTime_range] at hit ⊢
  let D := Ioo (min a b) (max a b)
  have closed := (isOpen_Ioo.isClosed_compl.isCompact.image cf :
    IsCompact (f '' Dᶜ)).isClosed
  have away : p ∉ f '' Dᶜ := by
    rintro ⟨s, outside, rfl⟩
    obtain ⟨u, hu, eq⟩ := hit (mem_range_self s)
    have inside : s ∈ uIcc a b := fi eq ▸ hu
    have sa : s ≠ a := fun h => first (congrArg f h)
    have sb : s ≠ b := fun h => last (congrArg f h)
    apply outside
    unfold D
    rw [mem_Ioo, min_lt_iff, lt_max_iff]
    rcases mem_uIcc.mp inside with h | h
    · exact ⟨.inl (h.1.lt_of_ne sa.symm), .inr (h.2.lt_of_ne sb)⟩
    · exact ⟨.inr (h.1.lt_of_ne sb.symm), .inl (h.2.lt_of_ne sa)⟩
  filter_upwards [closed.isOpen_compl.mem_nhds away] with q far
  rintro ⟨s, rfl⟩
  have hs : s ∈ D := by_contra fun bad => far ⟨s,bad,rfl⟩
  exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩

private noncomputable def margin : Strand → Plane → ℝ
  | .up => fun z => z.2 - z.1
  | .down => fun z => z.2 + z.1
  | .middle => fun z => 1 - z.2

private theorem margin_ct (i : Strand) : Continuous (margin i) := by
  cases i <;> simp only [margin] <;> fun_prop

private theorem margin_zero (i : Strand) (z : Plane) : OnLine i z ↔ margin i z = 0 := by
  cases i <;> simp only [OnLine, margin] <;> constructor <;> intro h <;> linarith

private theorem in_face (i : Strand) (z : Plane) :
    level true z ≤ 0 ↔ 0 ≤ margin i z ∧ 0 ≤ margin (cyc i) z ∧ 0 ≤ margin (cyc (cyc i)) z := by
  simp only [level, phase, ↓reduceIte, one_mul, max_le_iff, sub_nonpos, abs_le]
  cases i <;> simp only [cyc, margin] <;> grind

private theorem distinct_lines (i : Strand) {z : Plane} (nc : ∀ k, z ≠ cornerMap k 0)
    (hit : OnLine i z) : ¬OnLine (cyc i) z ∧ ¬OnLine (cyc (cyc i)) z := by
  have a := nc .up
  have b := nc .down
  have c := nc .middle
  rcases z with ⟨x,y⟩
  cases i <;> simp [OnLine, cyc, cornerMap] at a b c hit ⊢ <;> grind

theorem line_stays (i : Strand) {z : Plane} (hz : level true z ≤ 0)
    (nc : ∀ k, z ≠ cornerMap k 0) : ∀ᶠ w in 𝓝 z, OnLine i w → level true w ≤ 0 := by
  by_cases hit : OnLine i z
  · obtain ⟨first, second⟩ := distinct_lines i nc hit
    obtain ⟨_, a, b⟩ := (in_face i z).mp hz
    have pos {j : Strand} (h : 0 ≤ margin j z) (ne : ¬OnLine j z) :
        ∀ᶠ w in 𝓝 z, 0 < margin j w :=
      continuousAt_const.eventually_lt (margin_ct j).continuousAt
        (h.lt_of_ne (Ne.symm (mt (margin_zero j z).mpr ne)))
    filter_upwards [pos a first, pos b second] with w u v line
    exact (in_face i w).mpr ⟨((margin_zero i w).mp line).ge, u.le, v.le⟩
  filter_upwards [(margin_ct i).continuousAt.eventually_ne (mt (margin_zero i z).mpr hit)]
    with w off line
  exact (off ((margin_zero i w).mp line)).elim

theorem line_boundary (i : Strand) {z : Plane} (hz : level true z ≤ 0)
    (nc : ∀ k, z ≠ cornerMap k 0) : ∀ᶠ w in 𝓝 z, OnLine i w → level true w = 0 := by
  filter_upwards [line_stays i hz nc] with w inside line
  exact (level_rim true w).mpr ((mem_modelTriangle true w).mp
    (edgeSide_subset _ i ((model_line i (inside line)).mpr line)))

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid} {S : Square A ht}

private theorem Alignment.edge_stays (L : Alignment S true) {z : Plane}
    (hz : level true z ≤ 0) (nc : ∀ k : Strand, z ≠ cornerMap k 0) (i : Strand) :
    ∀ᶠ q in 𝓝 (L.J z), q ∈ range (A.path (label t i)) →
      q ∈ edgeSide (originalTriangle A ht) i := by
  let T := originalTriangle A ht
  have hit : L.J z ∈ range (A.path (label t i)) → L.J z ∈ edgeSide T i := by
    intro mem
    have on := (model_line i hz).mpr ((L.face_test i hz).mp mem)
    unfold T
    rw [← L.side_image]
    exact mem_image_of_mem _ on
  have left : L.J z ≠ T.h 0 := by
    have a : L.J (cornerMap .up 0) = T.h 0 := by
      simpa [cornerMap, phase, T] using L.corner false
    exact fun eq => nc .up (L.J.injective (eq.trans a.symm))
  have right : L.J z ≠ T.h 1 := by
    have a : L.J (cornerMap .down 0) = T.h 1 := by
      simpa [cornerMap, phase, T] using L.corner true
    exact fun eq => nc .down (L.J.injective (eq.trans a.symm))
  have origin : L.J z ≠ T.f 1 := by
    have a : L.J (cornerMap .middle 0) = T.f 1 := by
      rw [show cornerMap .middle 0 = (0 : Plane) from by ext <;> simp [cornerMap]]
      exact L.origin
    exact fun eq => nc .middle (L.J.injective (eq.trans a.symm))
  cases i
  · exact near_segment (A.continuous t.a) (A.injective t.a) hit
      (fun eq => right (eq.trans T.hf.symm)) origin
  · exact near_segment (A.continuous t.b) (A.injective t.b) hit
      (fun eq => origin (eq.trans T.fg.symm)) (fun eq => left (eq.trans T.gh))
  · exact near_segment (A.continuous t.c) (A.injective t.c) hit left right

/-- Outside the three marked corners, the exact side test remains true
on an open neighborhood, including the exterior of the closed triangle. -/
theorem Alignment.open_side (L : Alignment S true) {z : Plane}
    (hz : level true z ≤ 0) (nc : ∀ k : Strand, z ≠ cornerMap k 0) :
    ∀ᶠ w in 𝓝 z, ∀ i : Strand, L.J w ∈ range (A.path (label t i)) ↔ OnLine i w := by
  have each (i : Strand) :
      ∀ᶠ w in 𝓝 z, L.J w ∈ range (A.path (label t i)) ↔ OnLine i w := by
    filter_upwards [L.J.continuous.continuousAt.eventually (L.edge_stays hz nc i),
      line_stays i hz nc] with w hits lines
    constructor
    · intro h
      have tri : L.J w ∈ triangle A ht := by
        rw [← original_carrier]
        exact edgeSide_subset _ _ (hits h)
      exact (L.face_test i ((L.boundary w).mpr tri).le).mp h
    · exact fun line => (L.face_test i (lines line)).mpr line
  filter_upwards [each .up, each .down, each .middle] with w up down middle i
  cases i <;> assumption

end Db666.R3
