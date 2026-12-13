import R3Sphere
import R3BoundaryMap

/-!
# The three marked sides of the original triangle

Start at the crossing of c and a. Follow a to b, then b to c, then c
to a. The side clocks preserve that cyclic order independently of the
directions stored on the individual edges.
-/

namespace Db666.R3

open D2Geometry D2Plane SphereReduction

variable {U : Drawing} (A : Chart U) {t : Triple} (ht : t.Valid)

noncomputable def originalTriangle : ThreeSides Plane :=
  let ab := ht.1
  let bc := ht.2.1
  let ac := ab.trans bc
  let hab := ht.2.2.1
  let hac := ht.2.2.2.1
  let hbc := ht.2.2.2.2
  let hba := (theta2610SimpleGraph.mustCross_symm t.b t.a).trans hab
  let hca := (theta2610SimpleGraph.mustCross_symm t.c t.a).trans hac
  let hcb := (theta2610SimpleGraph.mustCross_symm t.c t.b).trans hbc
  let ex := Concrete.exactArcs U
  ⟨sidePath A t.a t.c t.b hac hab, sidePath A t.b t.a t.c hba hbc,
    sidePath A t.c t.b t.a hcb hca,
    sidePath_continuous A hac hab, sidePath_continuous A hba hbc,
    sidePath_continuous A hcb hca,
    sidePath_injective A hac hab bc.ne', sidePath_injective A hba hbc ac.ne,
    sidePath_injective A hcb hca ab.ne',
    sidePath_join A hac hab hba hbc, sidePath_join A hba hbc hcb hca,
    sidePath_join A hcb hca hac hab,
    sidePath_only A ex hac hab hba hbc bc.ne' ac.ne,
    sidePath_only A ex hba hbc hcb hca ac.ne ab.ne',
    sidePath_only A ex hcb hca hac hab ab.ne' bc.ne'⟩

theorem original_carrier : (originalTriangle A ht).carrier = triangle A ht := by
  dsimp only [ThreeSides.carrier, originalTriangle]
  rw [sidePath_range_rev A ht.2.2.2.1 ht.2.2.1, sidePath_range A _ ht.2.2.2.2,
    sidePath_range_rev A (e := t.c)]
  rfl

end Db666.R3
