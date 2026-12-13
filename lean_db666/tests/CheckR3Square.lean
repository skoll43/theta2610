import R3Extensions

/-! Regressions for the two choices of orientation and the finite patch. -/

open Set OnePoint
open scoped unitInterval

namespace Db666.CheckR3Square

open R3 R3.Template D2Geometry D2Plane SphereReduction

theorem pole_at_zero : squareInversion ((0 : Plane) : Sphere) = ∞ :=
  outward_zero

theorem exterior_enters :
    squareInversion ((2,0) : Plane) = (((1/2,0) : Plane) : Sphere) := by
  rw [squareInversion_coe, outward, ite_eq_right (by simp)]
  apply congrArg OnePoint.some
  ext <;> norm_num [invert, Prod.norm_def, Prod.smul_mk]

theorem arbitrary_pole (p : Plane) : puncture p p = ∞ := puncture_center p

theorem fixed_boundary (x : Plane) (h : ‖x‖ = 1) :
    squareInversion x = (x : Sphere) := outward_unit h

theorem marked_corners (b : Bool) :
    (0 : Plane) ∈ (modelTriangle b).carrier ∧
    (1,phase b) ∈ (modelTriangle b).carrier ∧
    (-1,phase b) ∈ (modelTriangle b).carrier := by
  rw [mem_modelTriangle,mem_modelTriangle,mem_modelTriangle]
  cases b <;> norm_num [phase]

theorem both_interiors :
    level true (0,1/2) < 0 ∧ 0 < level false (0,1/2) ∧
    level false (0,-1/2) < 0 ∧ 0 < level true (0,-1/2) := by
  norm_num [level, phase, max_def]

theorem remote_ports (b : Bool) (i : Strand) (d : Bool) :
    0 < level b (Template.port (i,d)) := by
  cases i <;> cases d <;> cases b <;>
    norm_num [level, Template.port, strand, abscissa, Template.height, phase, roof, max_def]

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid}

theorem cut_count {N : Neighborhood A ht} {i j : Strand} {a b : Bool}
    (same : N.cuts.port (i,a) = N.cuts.port (j,b)) : i = j ∧ a = b :=
  Prod.mk.inj (N.cuts.port_injective same)

theorem preserved_primary (W : Site t A) (ht : t.Valid) (pole : Oriented A) :
    Theta2610Encoder.primaryAssign (flip (read A) t ht) =
      Theta2610Encoder.primaryAssign (read (W.chart ht)) :=
  ((W.replacement ht).realizes ht pole).2.1

#print axioms pole_at_zero
#print axioms exterior_enters
#print axioms arbitrary_pole
#print axioms fixed_boundary
#print axioms marked_corners
#print axioms both_interiors
#print axioms remote_ports
#print axioms cut_count
#print axioms preserved_primary

end Db666.CheckR3Square
