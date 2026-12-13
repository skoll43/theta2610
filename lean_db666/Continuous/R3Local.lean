import R3Marked
import R3Nested
import R3TailMatch
import R3Construction
import R3Minimum

/-!
# From a single local straightening to the SAT representative

The external theorem is a parameter of this module. The six cut points,
the isolation from all other edges and the realization after replacement
are results. The remaining condition concerns one simultaneous choice of
coordinates for the three middle subarcs.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder KSignedSum

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid}

/-- The small radius cuts the arms. The large radius confines the
operation. The three middle portions may leave the small square. -/
structure Neighborhood (A : Chart U) {t : Triple} (ht : t.Valid) where
  square : Square A ht
  r : ℝ
  R : ℝ
  lt : r < R
  cuts : SixEnds square r
  outside : ∀ e : Edge, t.Outside e → ∀ s : I, R < ‖square.F (A.path e s)‖
  ends : ∀ e : Edge, ∀ s : I, s = 0 ∨ s = 1 → R < ‖square.F (A.path e s)‖
  middle : ∀ i s, s ∈ Icc (cuts.lo i) (cuts.hi i) →
    ‖square.F (A.path (label t i) s)‖ < R

theorem Square.neighborhood (S : Square A ht) (free : Free (read A) t) :
    ∃ N : Neighborhood A ht, N.square = S := by
  obtain ⟨R,gt,out,ends⟩ := S.collar free
  have rangeR : ∀ᶠ x in 𝓝[>] (1:ℝ), x ∈ Ioo 1 R := Ioo_mem_nhdsGT gt
  obtain ⟨r,⟨hr,lt⟩,nest⟩ := (rangeR.and (S.nested gt)).exists
  obtain ⟨T⟩ := S.sixEnds hr (fun e s h => lt.trans (ends e s h))
  exact ⟨⟨S,r,R,lt,T,out,ends,nest T⟩,rfl⟩

theorem neighborhood_of_free (sf : RelativeSchoenflies) (pole : Oriented A)
    (ht : t.Valid) (free : Free (read A) t) :
    ∃ (B : Chart U), Oriented B ∧ Matches (read A) (read B) ∧ Nonempty (Neighborhood B ht) := by
  obtain ⟨B,first,same,⟨S⟩⟩ := square_of_free sf pole ht free
  obtain ⟨N,_⟩ := S.neighborhood (same.free ht free)
  exact ⟨B,first,same,⟨N⟩⟩

theorem Neighborhood.site (N : Neighborhood A ht) (fit : Fit N.cuts N.R) :
    Nonempty (Site t A) :=
  fit.site N.outside

theorem Neighborhood.patch (N : Neighborhood A ht) (fit : Fit N.cuts N.R) :
    ∃ V : Drawing, ∃ B : Chart V, Nonempty (Patch t A B) := by
  obtain ⟨W⟩ := N.site fit
  exact W.patch ht

theorem Neighborhood.realizes (N : Neighborhood A ht) (fit : Fit N.cuts N.R)
    (pole : Oriented A) :
    Drawn (flip (read A) t ht) ∧ K13.Model (primaryAssign (flip (read A) t ht)) := by
  obtain ⟨_,_,⟨patch⟩⟩ := N.patch fit
  have h := patch.realizes ht pole
  exact ⟨h.1,h.2.2⟩

/-- It suffices to straighten one admissible choice of cuts in a finite
chart. The conclusion asks for neither a second drawing nor any order,
rotation, sign, or parameter correspondence. -/
def CanFit (A : Chart U) {t : Triple} (ht : t.Valid) : Prop :=
  ∃ N : Neighborhood A ht, Nonempty (Fit N.cuts N.R)

def Straightening : Prop :=
  ∀ (U : Drawing) (A : Chart U), Oriented A → ∀ (t : Triple) (ht : t.Valid),
    Free (read A) t → (read A).crossOrder t.a t.b t.c = false →
    Nonempty (Neighborhood A ht) → CanFit A ht

theorem find_patch (sf : RelativeSchoenflies) (fit : Straightening) (pole : Oriented A)
    (ht : t.Valid) (free : Free (read A) t) (bad : (read A).crossOrder t.a t.b t.c = false) :
    ∃ B : Chart U, Oriented B ∧ Matches (read A) (read B) ∧
      ∃ V : Drawing, ∃ C : Chart V, Nonempty (Patch t B C) := by
  obtain ⟨B,first,same,N⟩ := neighborhood_of_free sf pole ht free
  have wrong := (same.order t.a t.b t.c ht.2.2.1 ht.2.2.2.1 ht.2.1.ne).symm.trans bad
  obtain ⟨D,⟨H⟩⟩ := fit U B first t ht (same.free ht free) wrong N
  exact ⟨B,first,same,D.patch H⟩

theorem patches_of_straightening (sf : RelativeSchoenflies) (fit : Straightening) :
    PatchExists := by
  intro U A pole t ht free bad _ _ _
  exact ⟨U,find_patch sf fit pole ht free bad⟩

/-- This implication uses the relative theorem directly, without a
separate use of a plane separation oracle. -/
theorem move_of_straightening (sf : RelativeSchoenflies) (fit : Straightening) : LocalMove := by
  intro U A pole t ht free bad
  obtain ⟨_,first,same,V,C,⟨patch⟩⟩ := find_patch sf fit pole ht free bad
  exact ⟨V,C,(patch.redrawn first).transfer same⟩

end Db666.R3
