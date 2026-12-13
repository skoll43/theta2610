import R3Extensions
import R3StraightModel

/-!
# Recognizing each strand on the closed triangular face

Two different sides share a vertex. Uniqueness of the crossing of
the corresponding edges forces any visit by one edge to the other
side to occur at that vertex.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open D2Plane D2Geometry SphereReduction Theta2610Encoder Template

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid} {S : Square A ht}

private theorem joint (T : ThreeSides Plane) {i j : Strand} (ne : i ≠ j) :
    ∃ x, x ∈ edgeSide T i ∧ x ∈ edgeSide T j := by
  cases i <;> cases j
  · exact (ne rfl).elim
  · exact ⟨_, ⟨1, rfl⟩, ⟨0, T.fg.symm⟩⟩
  · exact ⟨_, ⟨0, rfl⟩, ⟨1, T.hf⟩⟩
  · exact ⟨_, ⟨0, rfl⟩, ⟨1, T.fg⟩⟩
  · exact (ne rfl).elim
  · exact ⟨_, ⟨1, rfl⟩, ⟨0, T.gh.symm⟩⟩
  · exact ⟨_, ⟨1, rfl⟩, ⟨0, T.hf.symm⟩⟩
  · exact ⟨_, ⟨0, rfl⟩, ⟨1, T.gh⟩⟩
  · exact (ne rfl).elim

private theorem original_subset (i : Strand) :
    edgeSide (originalTriangle A ht) i ⊆ range (A.path (label t i)) := by
  cases i <;> rintro _ ⟨u,rfl⟩ <;> exact ⟨_,rfl⟩

private theorem own_side (i : Strand) {x : Plane} (hx : x ∈ triangle A ht)
    (mem : x ∈ range (A.path (label t i))) : x ∈ edgeSide (originalTriangle A ht) i := by
  rw [← original_carrier] at hx
  have someSide : ∃ j, x ∈ edgeSide (originalTriangle A ht) j := by
    rcases hx with (a | b) | c
    · exact ⟨.up,a⟩
    · exact ⟨.down,b⟩
    · exact ⟨.middle,c⟩
  obtain ⟨j,hj⟩ := someSide
  by_cases ne : i = j
  · exact ne.symm ▸ hj
  obtain ⟨y,yi,yj⟩ := joint (originalTriangle A ht) ne
  obtain ⟨s,rfl⟩ := mem
  obtain ⟨u,hu⟩ := original_subset j hj
  obtain ⟨v,rfl⟩ := original_subset i yi
  obtain ⟨w,hw⟩ := original_subset j yj
  rw [← Patch.time_from_meet A (ht.cross ne) hu.symm, Patch.time_from_meet A (ht.cross ne) hw.symm]
  exact yi

theorem model_line (i : Strand) {z : Plane} (hz : level true z ≤ 0) :
    z ∈ edgeSide (modelTriangle true) i ↔ OnLine i z := by
  have bounds : |z.1| ≤ z.2 ∧ z.2 ≤ 1 := by
    simpa only [level, phase, ↓reduceIte, one_mul, max_le_iff, sub_nonpos] using hz
  have mid := central ((bounds.1.trans bounds.2).trans (show (1 : ℝ) ≤ 2 by norm_num))
  have := abs_le.mp bounds.1
  cases i <;>
    simp only [edgeSide, modelTriangle, mem_modelSide, OnLine, meetX, Template.height,
      phase, ↓reduceIte, mid, one_mul, mem_uIcc] <;> grind

theorem Alignment.face_test (L : Alignment S true) (i : Strand) {z : Plane}
    (hz : level true z ≤ 0) :
    L.J z ∈ range (A.path (label t i)) ↔ OnLine i z := by
  have image : L.J z ∈ L.J '' edgeSide (modelTriangle true) i ↔ z ∈ edgeSide (modelTriangle true) i :=
    L.J.injective.mem_set_image
  rw [← model_line i hz, ← image, L.side_image]
  refine ⟨fun mem => own_side i ?_ mem, fun mem => original_subset i mem⟩
  rw [← L.closed_face]
  exact ⟨⟨z,hz,rfl⟩, mem_iUnion.mpr ⟨label t i,mem⟩⟩

theorem Alignment.face_away (L : Alignment S true) (free : Free (read A) t) {z : Plane}
    (hz : level true z ≤ 0) :
    (∀ e : Edge, t.Outside e → L.J z ∉ range (A.path e)) ∧
    (∀ (e : Edge) (s : I), s = 0 ∨ s = 1 → A.path e s ≠ L.J z) := by
  obtain ⟨r, big, out, ends⟩ := S.collar free
  have small : ‖S.F (L.J z)‖ < r := by
    rcases hz.lt_or_eq with h | h
    · exact ((L.inside z).mp h).trans big
    · exact ((S.boundary _).mpr ((L.boundary z).mp h)).trans_lt big
  constructor
  · rintro e he ⟨s,eq⟩
    exact small.not_ge (eq ▸ (out e he s).le)
  · intro e s hs eq
    exact small.not_ge (eq ▸ (ends e s hs).le)

end Db666.R3
