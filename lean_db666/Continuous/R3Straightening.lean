import R3FramedAlignment
import R3SquareFrame

/-!
# An actual extension for a compatible choice of six cuts

The input alignment can be prescribed on the triangle. The working
square and hence its first and last visit times are chosen afterwards.
In particular there is no minimum or inversion premise in the main result.
-/

namespace Db666.R3

open D2Geometry SphereReduction Template

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid} {S : Square A ht}

theorem Alignment.extensions (L : Alignment S true) (sf : RelativeSchoenflies)
    (free : Free (read A) t) :
    ∃ N : Neighborhood A ht, ∃ X : Extensions N, X.b = true ∧
      ∀ z, level true z = 0 → X.L.J z = L.J z := by
  obtain ⟨H,rim,box⟩ := square_frame
  exact L.extensions_with_frame sf free H rim box

theorem Square.extensions (S : Square A ht) (sf : RelativeSchoenflies)
    (free : Free (read A) t) : ∃ N : Neighborhood A ht, Nonempty (Extensions N) := by
  obtain ⟨L⟩ := S.align sf true
  obtain ⟨N,X,_⟩ := L.extensions sf free
  exact ⟨N,⟨X⟩⟩

theorem Square.canFit (S : Square A ht) (sf : RelativeSchoenflies)
    (free : Free (read A) t) : CanFit A ht := by
  obtain ⟨N,⟨X⟩⟩ := S.extensions sf free
  exact ⟨N,⟨X.fit⟩⟩

theorem extensions_of_free (sf : RelativeSchoenflies) (pole : Oriented A)
    (ht : t.Valid) (free : Free (read A) t) :
    ∃ B : Chart U, Oriented B ∧ Matches (read A) (read B) ∧
      ∃ N : Neighborhood B ht, Nonempty (Extensions N) := by
  obtain ⟨B,first,same,⟨T⟩⟩ := square_of_free sf pole ht free
  exact ⟨B,first,same,T.extensions sf (same.free ht free)⟩

theorem straightening_of_schoenflies (sf : RelativeSchoenflies) : Straightening := by
  rintro U A _ t ht free _ ⟨N⟩
  exact N.square.canFit sf free

theorem fit_minimum_of_schoenflies (sf : RelativeSchoenflies) : FitAtMinimum := by
  intro U A pole _ t ht free bad N
  exact straightening_of_schoenflies sf U A pole t ht free bad N

end Db666.R3
