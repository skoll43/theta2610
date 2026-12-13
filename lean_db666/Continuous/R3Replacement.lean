import R3Inside
import R3Outside
import R3PatchOrder

/-!
# Realization of the combinatorial flip by a square patch

No sign or order law is assumed of the two charts in a patch. Derive
adjacency from the location of all outside contacts. Prove that the
replaced drawing has the predicted primary assignment and therefore
a model of K13 with those primaries.
-/

open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template Template.Exterior

variable {U V U' : Drawing} {A : Chart U} {B : Chart V} {A' : Chart U'} {t : Triple}

namespace Patch

variable (W : Patch t A B)

include W in
theorem sign (e f : Edge) (h : Cross e f) :
    A.turnSign (Concrete.exactArcs U) e f = B.turnSign (Concrete.exactArcs V) e f := by
  rcases label_cases t e with out|⟨i,rfl⟩
  · exact W.outside_sign out h
  rcases label_cases t f with out|⟨j,rfl⟩
  · have rev := (theta2610SimpleGraph.mustCross_symm f _).trans h
    rw [A.turnSign_antisymm _ (Concrete.alternating A) _ _ h,
      B.turnSign_antisymm _ (Concrete.alternating B) _ _ h,W.outside_sign out rev]
  · exact W.inside_sign i j h

include W in
private theorem adjacent (i j k : Strand)
    (hx : Cross (label t i) (label t j)) (hy : Cross (label t i) (label t k))
    (other : ∀ f, f ≠ label t i → f ≠ label t j → f ≠ label t k → t.Outside f) :
    Adj (read A) (label t i) (label t j) (label t k) := by
  intro f hf fx fy
  obtain ⟨s,eq,ext⟩ := W.exterior_position i (other f (cross_ne hf).symm fx fy) hf
  let p := Concrete.parameters U
  rw [Bool.eq_iff_iff, chart_order,chart_order,p.crossingTime_eq_parameter _ _ hx,
    p.crossingTime_eq_parameter _ _ hy,p.crossingTime_eq_parameter _ _ hf,
    W.clock_before i j hx,W.clock_before i k hy,eq]
  change W.tick i (clock W.b i j) < W.tick i s ↔ W.tick i (clock W.b i k) < W.tick i s
  rcases W.direction i with m | m
  · rw [m.lt_iff_lt,m.lt_iff_lt]
    rcases ext with l|r
    · exact iff_of_false (l _ _).not_gt (l _ _).not_gt
    · exact iff_of_true (r _ _) (r _ _)
  · rw [m.lt_iff_gt,m.lt_iff_gt]
    rcases ext with l|r
    · exact iff_of_true (l _ _) (l _ _)
    · exact iff_of_false (r _ _).not_gt (r _ _).not_gt

include W in
theorem free (ht : t.Valid) : Free (read A) t := by
  obtain ⟨_,_,ab,ac,bc⟩ := ht
  have rev : ∀ {e f : Edge}, Cross e f → Cross f e :=
    fun {e f} h => (theta2610SimpleGraph.mustCross_symm f e).trans h
  exact ⟨W.adjacent .up .down .middle ab ac (fun _ a b c => ⟨a,b,c⟩),
    W.adjacent .down .up .middle (rev ab) bc (fun _ b a c => ⟨a,b,c⟩),
    W.adjacent .middle .up .down (rev ac) (rev bc) (fun _ c a b => ⟨a,b,c⟩)⟩

include W in
theorem redrawn (pole : Oriented A) : Redrawn t A B :=
  ⟨W.oriented pole, W.sign, fun _ _ _ => W.order⟩

include W in
theorem realizes (ht : t.Valid) (pole : Oriented A) :
    Drawn (flip (read A) t ht) ∧
    primaryAssign (flip (read A) t ht) = primaryAssign (read B) ∧
    K13.Model (primaryAssign (flip (read A) t ht)) := by
  have m := (W.redrawn pole).matches ht (W.free ht)
  have h : Drawn (flip (read A) t ht) := ⟨V,B,W.oriented pole,m⟩
  exact ⟨h,m.primary,h.k13⟩

end Patch

theorem Redrawn.transfer (m : Matches (read A) (read A')) (h : Redrawn t A' B) :
    Redrawn t A B := by
  refine ⟨h.pole,fun e x hx => (m.sign e x hx).trans (h.turns e x hx),?_⟩
  intro e x y hx hy xy
  rw [h.order e x y hx hy xy]
  split
  · rw [← chart_order A', ← chart_order A, m.order e y x hy hx xy.symm]
  · rw [← chart_order A', ← chart_order A, m.order e x y hx hy xy]

/-- The given chart may have its puncture in the empty region. Before
placing the square one may use a different chart or a regularization,
provided it represents the same primary data and first pole. -/
def PatchExists : Prop :=
  ∀ (U : Drawing) (A : Chart U), Oriented A → ∀ (t : Triple) (ht : t.Valid),
    Free (read A) t → (read A).crossOrder t.a t.b t.c = false →
    ∀ W Z : Set Plane, EmptySide A ht W Z →
    ∃ U' : Drawing, ∃ A' : Chart U', Oriented A' ∧ Matches (read A) (read A') ∧
      ∃ V : Drawing, ∃ B : Chart V, Nonempty (Patch t A' B)

theorem face_move_of_patches (patches : PatchExists) : FaceMove := by
  intro U A pole t ht free bad W Z face
  obtain ⟨_,_,first,m,V,B,⟨patch⟩⟩ := patches U A pole t ht free bad W Z face
  exact ⟨V,B,(patch.redrawn first).transfer m⟩

end Db666.R3
