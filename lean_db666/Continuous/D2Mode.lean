import D2SimplePath
import D2Ranks

/-!
Transfer the two labelled encounters on a parametrized residual edge to
the finite interval code. The incident vertices determine the mode and the
order of the two parameters determines the orientation of the chord.
-/

open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}

/-- Extra parameters can be inserted before choosing ranks. A single ranking
then serves all the queries and both bank signs are left arbitrary. -/
structure Coded (P : ParameterizedEdges T) (c : Cut G) (e : Fin G.numEdges)
    (a x b l y d : I) : Prop where
  first : Contact T e c.e1 c.u c.v1 (P.edgePath e x)
  second : Contact T e c.e2 c.u c.v2 (P.edgePath e y)
  rank : ∀ extra : List I, ∃ (ρ : I → ℕ) (C : D2Chord.Cut),
    StrictMonoOn ρ {z | z ∈ (0 : I) :: 1 :: a :: x :: b :: l :: y :: d :: extra} ∧
    ρ 0 = 0 ∧ C.last = ρ 1 ∧
    C.j1.lo = ρ a ∧ C.j1.pos = ρ x ∧ C.j1.hi = ρ b ∧
    C.j2.lo = ρ l ∧ C.j2.pos = ρ y ∧ C.j2.hi = ρ d ∧
    C.mode = c.mode e ∧
    ∀ s₁ s₂, D2Chord.chords (c.mode e) s₁ s₂ (decide (x < y)) = C.gapFields s₁ s₂

theorem code_chord (P : ParameterizedEdges T) (c : Cut G) (e : Fin G.numEdges)
    (hu : ¬ Incident G e c.u) {a x b l y d : I}
    (hx : Contact T e c.e1 c.u c.v1 (P.edgePath e x))
    (hy : Contact T e c.e2 c.u c.v2 (P.edgePath e y))
    (ax : a ≤ x) (xb : x ≤ b) (ly : l ≤ y) (yd : y ≤ d) (gap : b < l ∨ d < a) :
    Coded P c e a x b l y d := by
  refine ⟨hx, hy, fun extra => ?_⟩
  obtain ⟨ρ, C, strict, zero, last, ra, rx, rb, rl, ry, rd⟩ := rank_cut ax xb ly yd gap extra
  let events : Set I := {z | z ∈ (0 : I) :: 1 :: a :: x :: b :: l :: y :: d :: extra}
  have mx : x ∈ events := by simp [events]
  have my : y ∈ events := by simp [events]
  have m₀ : (0 : I) ∈ events := by simp [events]
  have m₁ : (1 : I) ∈ events := by simp [events]
  have same {s t : I} (hs : s ∈ events) (ht : t ∈ events) :
      ρ s = ρ t ↔ P.edgePath e s = P.edgePath e t :=
    (strict.injOn.eq_iff hs ht).trans (P.injective e).eq_iff.symm
  have mode : C.mode = c.mode e := by
    apply c.mode_correct T hu hx hy C
    · rw [rx, ← zero, same mx m₀, Path.source]
    · rw [rx, last, same mx m₁, Path.target]
    · rw [ry, ← zero, same my m₀, Path.source]
    · rw [ry, last, same my m₁, Path.target]
  refine ⟨ρ, C, strict, zero, last, ra, rx, rb, rl, ry, rd, mode, ?_⟩
  intro s₁ s₂
  have order : C.j1.pos < C.j2.pos ↔ x < y := by
    rw [rx, ry, strict.lt_iff_lt mx my]
  simpa only [mode, order] using D2Chord.chords_correct C s₁ s₂

end Db666.D2Geometry
