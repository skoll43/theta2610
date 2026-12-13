import R3Glue
import R3Sphere

/-!
# A square patch on three edges of a sphere drawing

The common clock can run in either direction on each edge. Outside
paths are compared pointwise in the two plane charts. No comparison
of crossing orders or crossing signs is part of the patch data.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template

def label (t : Triple) : Strand → Edge
  | .up => t.a
  | .down => t.b
  | .middle => t.c

variable {U V : Drawing} {A : Chart U} {B : Chart V} {t : Triple}

theorem label_cases (t : Triple) (e : Edge) : t.Outside e ∨ ∃ i, e = label t i := by
  by_cases a : e = t.a
  · exact .inr ⟨.up,a⟩
  by_cases b : e = t.b
  · exact .inr ⟨.down,b⟩
  by_cases c : e = t.c
  · exact .inr ⟨.middle,c⟩
  exact .inl ⟨a,b,c⟩

structure Patch (t : Triple) (A : Chart U) (B : Chart V) where
  J : Plane → Plane
  E : Exterior J
  b : Bool
  tick : Strand → I ≃ₜ I
  direction : ∀ i, StrictMono (tick i) ∨ StrictAnti (tick i)
  before : ∀ i s, A.path (label t i) (tick i s) = E.path b i s
  after : ∀ i s, B.path (label t i) (tick i s) = E.path (!b) i s
  avoids : ∀ e, t.Outside e → Disjoint (range (A.path e)) (J '' Metric.ball 0 4)
  fixed : ∀ e, t.Outside e → A.path e = B.path e

end Db666.R3
