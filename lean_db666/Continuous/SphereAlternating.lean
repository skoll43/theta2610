import SpherePoleChoice

/-!
# Reflection preserves alternating crossings

Read the four arms in reverse order in the reflected chart. Reversing
each ordered triple cancels the sign change of reflection, and reversal
preserves the pairing of opposite arms modulo four.
-/

open scoped unitInterval

namespace Db666.D2Geometry.PlaneFamily

open D2Plane ContinuousCrossingOrder

private theorem mirror_reversed {f g k : I → Plane} (a : Tripod f g k) (pos : 0 < a.turn) :
    ∃ b : Tripod (M ∘ k) (M ∘ g) (M ∘ f), 0 < b.turn := by
  have rev {u w : I → Plane} (h : Fork u w) : Fork w u :=
    ⟨h.1.symm, fun t z eq => (h.2 z t eq.symm).symm⟩
  have t := a.mirror
  have c : Tripod (M ∘ k) (M ∘ f) (M ∘ g) :=
    ⟨t.third, t.first, t.second, t.hf, t.fg, t.gh⟩
  have b : Tripod (M ∘ k) (M ∘ g) (M ∘ f) :=
    ⟨t.third, t.second, t.first, rev t.gh, rev t.fg, rev t.hf⟩
  refine ⟨b, ?_⟩
  rw [c.swap_turn b, ← c.rotate_turn a.mirror, a.mirror_turn, neg_neg]
  exact pos

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable (A : PlaneFamily P) (h : ExactArcs T)

private def reflectArm (a : (A.system h).Arm) : (A.reflect.system h).Arm :=
  ⟨⟨a.gap.e, a.gap.a, a.gap.b, a.gap.seq⟩, a.side⟩

theorem reflect_alternating (alt : A.Alternating h) : A.reflect.Alternating h := by
  rintro _ ⟨e, d, hc, rfl⟩
  let p := A.path e (P.crossingParameter e d hc)
  obtain ⟨a, order, visits⟩ := alt p ⟨e, d, hc, rfl⟩
  refine ⟨fun i => A.reflectArm h (a i.rev), ?_, ?_⟩
  · intro i j k ij jk
    obtain ⟨tr, pos⟩ := order k.rev j.rev i.rev (Fin.rev_lt_rev.mpr jk) (Fin.rev_lt_rev.mpr ij)
    exact mirror_reversed tr pos
  · intro f t hit
    have eq : (A.system h).f f t = p := M.injective hit
    obtain ⟨i, j, opp, labels⟩ := visits f t eq
    have opposite : ∀ u : Fin 4, (u + 2).rev = u.rev + 2 := by decide
    refine ⟨i.rev, j.rev, by rw [opp, opposite], ?_⟩
    simp only [Fin.rev_rev]
    exact labels

/-- Normalize the first pole while keeping the alternating order of
all crossings in a chart of the same original drawing. -/
theorem choose_alternating (alt : A.Alternating h) :
    ∃ B : PlaneFamily P, B.Alternating h ∧ (B.system h).PoleTurn false 0 0 2 8 := by
  obtain ⟨B, rfl | rfl, turn⟩ := A.choose_pole h
  · exact ⟨_, alt, turn⟩
  · exact ⟨_, A.reflect_alternating h alt, turn⟩

end Db666.D2Geometry.PlaneFamily
