import KReading
import KMeets

/-!
# K2. The arc predicate on actual boundary points

The three comparisons may already be cached. Their defining clauses
suffice for correctness. An output of the parity computation, with
space reserved after the input literals, can be added to this cache.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Edge} {r : ℝ}
variable {C : CrossBlocks D} {fn : Assign}
variable {mirror : Bool}
variable {x y z : KPortAt D e r}

namespace KPortAt

open KPortOrder

variable (x y z : KPortAt D e r)

def comparePort (start : ℕ) : Signal × CNF :=
  KCompare.prec (extractTheta2610PoleBits T).1 e x.label y.label start

theorem compare_iff (start : ℕ) (keep : Agrees 1939 C.bandPrimary fn) (xy : x ≠ y) :
    (x.comparePort y start).2.eval fn = true ↔
      eval fn (x.comparePort y start).1 = before (x.code C) (y.code C) :=
  KCompare.prec_iff _ _ keep x.valid y.valid (label_injective.ne xy)

end KPortAt

namespace KChart

open KPortOrder KPortAt

variable (A : KChart D e r) (B : D.KAdapted e r) (ex : ExactArcs T) (poles : D.Poles)
    (keep : Agrees 1939 C.bandPrimary fn) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    {a b d : ℕ} (xzDef : (x.comparePort z a).2.eval fn = true)
    (zyDef : (z.comparePort y b).2.eval fn = true)
    (yxDef : (y.comparePort x d).2.eval fn = true)

include A B ex poles keep xy yz zx xzDef zyDef yxDef

theorem in_arc (next : ℕ)
    (gates : (inArc next (x.comparePort z a).1 (z.comparePort y b).1
      (y.comparePort x d).1).2.eval fn = true) :
    eval fn (inArc next (x.comparePort z a).1 (z.comparePort y b).1
      (y.comparePort x d).1).1 = true ↔ A.cw x.point y.point z.point := by
  have inj := code_injective (e := e) (r := r) C
  have h := inArc_sound (x.code C).slot (y.code C).slot (z.code C).slot
    (slot_ne (inj.ne zx.symm)) (slot_ne (inj.ne yz.symm)) (slot_ne (inj.ne xy.symm))
    fn next _ _ _ ((x.compare_iff z a keep zx.symm).mp xzDef)
    ((z.compare_iff y b keep yz.symm).mp zyDef) ((y.compare_iff x d keep xy.symm).mp yxDef) gates
  rw [h]
  exact (A.slots B ex poles C x y z xy yz zx).symm

theorem in_arc_extend (next : ℕ) (xz : Earlier next (x.comparePort z a).1)
    (zy : Earlier next (z.comparePort y b).1) (yx : Earlier next (y.comparePort x d).1) :
    let out := inArc next (x.comparePort z a).1 (z.comparePort y b).1 (y.comparePort x d).1
    ∃ g : Assign, Agrees next fn g ∧ out.2.eval g = true ∧
      (eval g out.1 = true ↔ A.cw x.point y.point z.point) := by
  have inj := code_injective (e := e) (r := r) C
  obtain ⟨g,fixed,sat,eq⟩ := inArc_extend (x.code C) (y.code C) (z.code C)
    (inj.ne zx.symm) (inj.ne yz.symm) (inj.ne xy.symm) fn next _ _ _
    ((x.compare_iff z a keep zx.symm).mp xzDef)
    ((z.compare_iff y b keep yz.symm).mp zyDef) ((y.compare_iff x d keep xy.symm).mp yxDef) xz zy yx
  refine ⟨g,fixed,sat,?_⟩
  rw [eq]
  exact (A.slots B ex poles C x y z xy yz zx).symm

end KChart
end Db666.D2Geometry
