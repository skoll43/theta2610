import SymGraph

/-!
# Reversal of simple arcs

The parameter involution interchanges the ends, preserves interior
points and leaves each range, hence each transverse chart, unchanged.
-/

open Set
open scoped unitInterval

namespace Db666.ThetaSym

open D2Plane D2Geometry

noncomputable def revArc (a : Concrete.SimpleArc) : Concrete.SimpleArc where
  path := a.path ∘ unitInterval.symm
  continuous := a.continuous.comp unitInterval.continuous_symm
  injective := a.injective.comp unitInterval.symm_involutive.injective

theorem revArc_path (a : Concrete.SimpleArc) (s : I) :
    (revArc a).path s = a.path (unitInterval.symm s) := rfl

theorem revArc_range (a : Concrete.SimpleArc) :
    range (revArc a).path = range a.path :=
  unitInterval.symm_involutive.surjective.range_comp a.path

private theorem symm_open {s : I} (hs : s ∈ Ioo (0:I) 1) :
    unitInterval.symm s ∈ Ioo (0:I) 1 := by
  exact ⟨by simpa using unitInterval.symm_lt_symm.mpr hs.2,
    by simpa using unitInterval.symm_lt_symm.mpr hs.1⟩

theorem revArc_interior (a : Concrete.SimpleArc) (p : Sphere) :
    (revArc a).Interior p ↔ a.Interior p := by
  constructor
  · rintro ⟨s,hs,eq⟩
    exact ⟨_,symm_open hs,eq⟩
  · rintro ⟨s,hs,eq⟩
    exact ⟨_,symm_open hs,by rw [revArc_path,unitInterval.symm_symm,eq]⟩

theorem revArc_axes (a b : Concrete.SimpleArc) (p : Sphere) :
    Concrete.Axes (revArc a) (revArc b) p ↔ Concrete.Axes a b p := by
  simp only [Concrete.Axes, revArc_range]

theorem revArc_crosses (a b : Concrete.SimpleArc) (p : Sphere) :
    Concrete.Crosses (revArc a) (revArc b) p ↔ Concrete.Crosses a b p := by
  simp only [Concrete.Crosses,revArc_interior,revArc_axes]

end Db666.ThetaSym
