import D2Cyclic
import Mathlib.Analysis.Complex.CoveringMap

/-! Complex coordinates and the sum of the three principal turns. -/

namespace Db666.D2Geometry

open D2Plane
open scoped unitInterval

noncomputable def planeZ (p : Plane) : ℂ := ⟨p.1, p.2⟩

noncomputable def secant (f g : I → Plane) (t : I) : ℂ :=
  planeZ (g t - f (unitInterval.symm t)) / planeZ (f 0 - f 1)

noncomputable def turnSum (p q r : Plane) : ℝ :=
  (planeZ q / (-planeZ p)).arg + (planeZ r / (-planeZ q)).arg +
    (planeZ p / (-planeZ r)).arg

end Db666.D2Geometry
