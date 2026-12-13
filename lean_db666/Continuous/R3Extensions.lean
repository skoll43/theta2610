import R3Alignment
import R3LocalMinimum

/-!
# The six continuations beyond the already matched sides

The new matching test concerns only the two pieces of each strand
outside its closed side. No clock, permutation of the six endpoints,
or drawing after replacement is needed in this test.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template

def edgeSide (T : ThreeSides Plane) (i : Strand) : Set Plane :=
  match i with
  | .up => range T.f
  | .down => range T.g
  | .middle => range T.h

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid} {b : Bool}

theorem edgeSide_subset (T : ThreeSides Plane) (i : Strand) :
    edgeSide T i ⊆ T.carrier := by
  cases i
  · rintro _ ⟨u,rfl⟩; exact T.mem_f u
  · rintro _ ⟨u,rfl⟩; exact T.mem_g u
  · rintro _ ⟨u,rfl⟩; exact T.mem_h u

theorem Alignment.side_image {S : Square A ht} (L : Alignment S b) (i : Strand) :
    L.J '' edgeSide (modelTriangle b) i = edgeSide (originalTriangle A ht) i := by
  cases i <;> rw [edgeSide,edgeSide,← range_comp]
  · exact congrArg range (funext L.up)
  · exact congrArg range (funext L.down)
  · exact congrArg range (funext L.middle)

theorem model_subset (b : Bool) (i : Strand) :
    edgeSide (modelTriangle b) i ⊆ range (strand b i) := by
  cases i <;> rintro _ ⟨u,rfl⟩ <;> exact ⟨_,rfl⟩

theorem Neighborhood.side_subset (N : Neighborhood A ht) (i : Strand) :
    edgeSide (originalTriangle A ht) i ⊆
      A.path (label t i) '' Icc (N.cuts.lo i) (N.cuts.hi i) := by
  intro x hx
  have low : ‖N.square.F x‖ = 1 := by
    rw [N.square.boundary,← original_carrier]
    exact edgeSide_subset _ _ hx
  have mem : x ∈ range (A.path (label t i)) := by
    cases i <;> obtain ⟨u,rfl⟩ := hx <;> exact ⟨_,rfl⟩
  obtain ⟨s,rfl⟩ := mem
  exact ⟨s,⟨le_of_not_gt fun lt => N.cuts.rad.not_ge ((N.cuts.first i s lt).le.trans_eq low),
    le_of_not_gt fun lt => N.cuts.rad.not_ge ((N.cuts.last i s lt).le.trans_eq low)⟩,rfl⟩

/-- Choose a boundary extension whose continuation also carries the
six short branches. The last two clauses isolate its working square. -/
structure Extensions (N : Neighborhood A ht) where
  b : Bool
  L : Alignment N.square b
  branches : ∀ i,
    L.J '' (range (strand b i) \ edgeSide (modelTriangle b) i) =
      A.path (label t i) '' Icc (N.cuts.lo i) (N.cuts.hi i) \
        edgeSide (originalTriangle A ht) i
  small : ∀ x ∈ Metric.ball (0 : Plane) 4, ‖N.square.F (L.J x)‖ < N.R
  away : ∀ i d u, u < 1 → N.cuts.arm i d u ∉ L.J '' Metric.closedBall 0 4

variable {N : Neighborhood A ht} (X : Extensions N)

noncomputable def Extensions.fit : Fit N.cuts N.R where
  J := X.L.J
  b := X.b
  central i := by
    calc
      _ = X.L.J '' ((range (strand X.b i) \ edgeSide (modelTriangle X.b) i) ∪
          edgeSide (modelTriangle X.b) i) := by rw [sdiff_union_of_subset (model_subset _ _)]
      _ = _ := by rw [image_union,X.branches,X.L.side_image,sdiff_union_of_subset (N.side_subset i)]
  small := X.small
  away := X.away

theorem Extensions.redrawn (pole : Oriented A) (X : Extensions N) :
    ∃ V : Drawing, ∃ B : Chart V, Redrawn t A B := by
  obtain ⟨V,B,⟨W⟩⟩ := N.patch X.fit
  exact ⟨V,B,W.redrawn pole⟩

theorem Extensions.excluded (minA : Minimum (read A)) (pole : Oriented A)
    (free : Free (read A) t) (bad : (read A).crossOrder t.a t.b t.c = false)
    (D : Neighborhood A ht) : IsEmpty (Extensions D) :=
  ⟨fun Y => (no_fit_of_no_site (minA.no_site pole ht free bad) D).false Y.fit⟩

end Db666.R3
