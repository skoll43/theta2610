import Mathlib.Topology.Path

/-!
D2-01, §3. The part of a parametrized residual edge between two
successive encounter intervals forms a proper chord of the closed region.
-/

open scoped unitInterval

namespace Db666.D2Geometry

/-- The closed interval is embedded and connected. Exactly its two distinct
endpoints lie on the frontier, with the open chord in the interior. -/
structure ProperChord {X : Type} [TopologicalSpace X] (g : I → X) (D : Set X)
    (b c : I) : Prop where
  lt : b < c
  ends_ne : g b ≠ g c
  embedding : Topology.IsEmbedding (fun t : Set.Icc b c => g t.val)
  subset : g '' Set.Icc b c ⊆ D
  boundary : (g '' Set.Icc b c) ∩ frontier D = {g b, g c}
  open_subset : g '' Set.Ioo b c ⊆ interior D
  connected : IsConnected (g '' Set.Icc b c)

theorem proper_chord {X : Type} [TopologicalSpace X] [T2Space X] {g : I → X}
    (hg : Continuous g) (inj : Function.Injective g) {D : Set X} (hd : IsClosed D)
    {b c : I} (lt : b < c) (hb : g b ∈ frontier D) (hc : g c ∈ frontier D)
    (open_gap : ∀ z ∈ Set.Ioo b c, g z ∈ interior D) : ProperChord g D b c := by
  have classify (z : I) (hz : z ∈ Set.Icc b c) :
      g z = g b ∨ g z = g c ∨ g z ∈ interior D := by
    rcases hz.1.eq_or_lt with h | h
    · exact .inl (congrArg g h.symm)
    rcases hz.2.eq_or_lt with h' | h'
    · exact .inr (.inl (congrArg g h'))
    exact .inr (.inr (open_gap z ⟨h, h'⟩))
  refine ⟨lt, inj.ne lt.ne, (hg.isClosedEmbedding inj).isEmbedding.comp
    Topology.IsEmbedding.subtypeVal, ?_, ?_, Set.image_subset_iff.mpr open_gap,
    (isConnected_Icc lt.le).image g hg.continuousOn⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases classify z hz with h | h | h
    · exact h.symm ▸ hd.frontier_subset hb
    · exact h.symm ▸ hd.frontier_subset hc
    · exact interior_subset h
  · ext p
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hfront⟩
      exact (classify z hz).imp_right (fun h => h.resolve_right hfront.2)
    · rintro (rfl | rfl)
      · exact ⟨⟨b, Set.left_mem_Icc.mpr lt.le, rfl⟩, hb⟩
      · exact ⟨⟨c, Set.right_mem_Icc.mpr lt.le, rfl⟩, hc⟩

end Db666.D2Geometry
