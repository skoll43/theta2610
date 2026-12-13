import D2Tube
import D2Terminal

/-!
# K1. A terminal leg in the complement of a band

The parameter starts at the incident vertex of the stored edge.
The first contact with the closed band is its port.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S G} {P : ParameterizedEdges T}

structure KLegTime (D : PlanarDrawing P) (e : Fin G.numEdges) (r : ℝ)
    (v : Fin G.numVerts) (f : Fin G.numEdges) (z : I) : Prop where
  inc : Incident G f v
  ne : terminalTime G v f ≠ z
  level : tubeHeight (range (D.path e)) (D.path f z) = r
  outside : ∀ t ∈ uIcc (terminalTime G v f) z, t ≠ z →
    r < tubeHeight (range (D.path e)) (D.path f t)

end Db666.D2Geometry
