import D2BandReadings

/-!
# Germs of the branches of a tripod

Only the open part of a branch has a direction. The scale is allowed to
depend on the parameter, so the condition is invariant under a retiming.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

/-- Direction when traversing the parameter interval from i towards j. -/
def StartsToward (f : I → Plane) (i j : I) (d : Plane) : Prop :=
  ∀ᶠ t in 𝓝 i, t ∈ Set.uIcc i j → t ≠ i → ∃ s : ℝ, 0 < s ∧ f t - f i = s • d

/-- Two branches intersect only at the common initial parameter. -/
def Fork (f g : I → Plane) : Prop :=
  f 0 = g 0 ∧ ∀ a b, f a = g b → a = 0 ∧ b = 0

/-- A parametrized tripod with no order imposed on its arms. -/
structure Tripod (f g h : I → Plane) : Prop where
  first : Continuous f
  second : Continuous g
  third : Continuous h
  fg : Fork f g
  gh : Fork g h
  hf : Fork h f

end Db666.D2Geometry
