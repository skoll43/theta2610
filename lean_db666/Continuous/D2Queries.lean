import D2Mode
import D2Slices

/-!
D2-01. For all residual crossings on the same edge, a single ranking
computes which crossings belong to the actual chord between the two
removed intervals. A transverse crossing cannot be a terminal vertex,
and avoidance of the closed collar excludes the ports themselves.
-/

open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {e : Fin G.numEdges}
variable {a x b l y d : I} {h : S.Point → ℝ} {r : ℝ}

omit [TopologicalSpace S.Point] in
private theorem contact_ne {f : Fin G.numEdges} {u v : Fin G.numVerts} {q : S.Point}
    (hc : Contact T e f u v q) : e ≠ f := by
  rintro rfl
  have left : T.vertexPos (G.endpoints e).1 = q :=
    (hc.unique _).mp ⟨.inl rfl, .inl rfl⟩
  have right : T.vertexPos (G.endpoints e).2 = q :=
    (hc.unique _).mp ⟨.inr (.inl rfl), .inr (.inl rfl)⟩
  exact G.no_loops e (T.vertexPos_inj _ _ (left.trans right.symm))

theorem Coded.residual (coded : Coded P c e a x b l y d) : c.Residual e :=
  ⟨contact_ne coded.first, contact_ne coded.second⟩

theorem Two.outside_iff {g : I → ℝ} (p : Two g r x y a b l d) (t : I) :
    r < g t ↔ (t < a ∨ b < t) ∧ (t < l ∨ d < t) := by
  rw [← not_le, p.sublevel]
  simp only [Set.mem_union, Set.mem_Icc, not_or, not_and_or, not_le]

/-- The union selects the correct direction even when the second contact
precedes the first. Outside the collar, membership in the closed chord is
equivalent to membership in the open gap. -/
theorem Two.gap_iff_image {X : Type} {g : I → X} {height : X → ℝ} {t : I}
    (p : Two (height ∘ g) r x y a b l d) (inj : Function.Injective g)
    (out : r < height (g t)) :
    ((b < t ∧ t < l) ∨ (d < t ∧ t < a)) ↔
      g t ∈ g '' (Set.Icc b l ∪ Set.Icc d a) := by
  rw [inj.mem_set_image, Set.mem_union, Set.mem_Icc, Set.mem_Icc]
  obtain ⟨off₁, off₂⟩ := (p.outside_iff t).mp out
  have ab := p.first.before.trans p.first.after
  have ld := p.second.before.trans p.second.after
  constructor
  · exact Or.imp (fun u => ⟨u.1.le, u.2.le⟩) (fun u => ⟨u.1.le, u.2.le⟩)
  · rintro (u | u)
    · exact .inl ⟨off₁.resolve_left (ab.trans u.1).not_gt,
        off₂.resolve_right (u.2.trans ld).not_gt⟩
    · exact .inr ⟨off₂.resolve_left (ld.trans u.1).not_gt,
        off₁.resolve_right (u.2.trans ab).not_gt⟩

/-- One finite cut simultaneously decodes the field order and every
recorded transverse crossing with another residual edge. -/
theorem Coded.queries (coded : Coded P c e a x b l y d)
    (p : Two (h ∘ P.edgePath e) r x y a b l d)
    (avoid : ∀ q, c.External T q → r < h q) (extra : List I) :
    ∃ (ρ : I → ℕ) (C : D2Chord.Cut),
    StrictMonoOn ρ {z | z ∈ (0 : I) :: 1 :: a :: x :: b :: l :: y :: d :: extra} ∧
    ρ 0 = 0 ∧ C.last = ρ 1 ∧
    C.j1.lo = ρ a ∧ C.j1.pos = ρ x ∧ C.j1.hi = ρ b ∧
    C.j2.lo = ρ l ∧ C.j2.pos = ρ y ∧ C.j2.hi = ρ d ∧
    C.mode = c.mode e ∧
    (∀ s₁ s₂, D2Chord.chords (c.mode e) s₁ s₂ (decide (x < y)) = C.gapFields s₁ s₂) ∧
    ∀ t ∈ extra, (∃ f, c.Residual f ∧
      S.crossesTransverselyAt (T.edgeArc e) (T.edgeArc f) (P.edgePath e t)) →
      D2Chord.External C (ρ t) ∧
      (D2Chord.meetsChord (c.mode e) C.j1.pos C.j2.pos (ρ t) = true ↔
        (b < t ∧ t < l) ∨ (d < t ∧ t < a)) ∧
      (D2Chord.meetsChord (c.mode e) C.j1.pos C.j2.pos (ρ t) = true ↔
        P.edgePath e t ∈ P.edgePath e '' (Set.Icc b l ∪ Set.Icc d a)) := by
  obtain ⟨ρ, C, strict, zero, last, ra, rx, rb, rl, ry, rd, mode, fields⟩ := coded.rank extra
  refine ⟨ρ, C, strict, zero, last, ra, rx, rb, rl, ry, rd, mode, fields, ?_⟩
  rintro t ht ⟨f, hf, cross⟩
  have inside := (S.transverse_in_interior _ _ _ cross).1
  have interior : 0 < t ∧ t < 1 := by
    constructor
    · refine unitInterval.nonneg'.lt_of_ne fun eq => ?_
      apply T.edge_no_extra_vertex e (G.endpoints e).1
      simpa [← eq] using inside
    · refine unitInterval.le_one'.lt_of_ne fun eq => ?_
      apply T.edge_no_extra_vertex e (G.endpoints e).2
      simpa [eq] using inside
  have out := avoid (P.edgePath e t) (.inr ⟨e, f, coded.residual, hf, cross⟩)
  have off := (p.outside_iff t).mp out
  obtain ⟨ext, gap⟩ := rank_meetsChord_iff strict zero last ra rb rl rd ht interior off.1 off.2
  rw [mode] at gap
  exact ⟨ext, gap, gap.trans (p.gap_iff_image (P.injective e) out)⟩

end Db666.D2Geometry
