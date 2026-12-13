import D2ArcSystem
import D2Cyclic

/-! Opposite branches of a four-ray fan at a marked point. -/

open Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

def LocalFan {E : Type} (F : E → I → Plane) (p : Plane) : Prop :=
  ∃ v : Fin 4 → Plane, (∀ i, v i ≠ 0) ∧
    (∀ i j k, i < j → j < k → CycleCW (v i) (v j) (v k)) ∧
    ∀ e t, F e t = p → ∃ i j : Fin 4, j = i + 2 ∧
      ∀ᶠ z in 𝓝 t, F e z = p +
        (if t ≤ z then ((z : ℝ) - t) • v i else ((t : ℝ) - z) • v j)

end Db666.D2Geometry
