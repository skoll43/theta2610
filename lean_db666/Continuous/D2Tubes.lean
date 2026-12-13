import D2Polyline

/-!
# Disjoint neighbourhoods and gluing finitely many pieces

Separate each ordered pair of different compact sets. For each index,
intersect all the neighbourhoods chosen on its side of a pair and remove
its forbidden compact set. Finiteness keeps the intersections open.
-/

namespace Db666.D2Geometry

open D2Plane Set

theorem disjoint_tubes {ι : Type} [Finite ι] {K B : ι → Set Plane}
    (ck : ∀ i, IsCompact (K i)) (cb : ∀ i, IsCompact (B i))
    (kb : ∀ i, Disjoint (K i) (B i))
    (kk : ∀ i j, i ≠ j → Disjoint (K i) (K j)) :
    ∃ U : ι → Set Plane, (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧
      (∀ i, Disjoint (U i) (B i)) ∧ ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
  have pair (i j : ι) : ∃ L R : Set Plane,
      IsOpen L ∧ IsOpen R ∧ K i ⊆ L ∧ K j ⊆ R ∧ (i ≠ j → Disjoint L R) := by
    by_cases eq : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun ne => (ne eq).elim⟩
    obtain ⟨L, R, ol, or', l, r, disj⟩ :=
      SeparatedNhds.of_isCompact_isCompact (ck i) (ck j) (kk i j eq)
    exact ⟨L, R, ol, or', l, r, fun _ => disj⟩
  choose L R h using pair
  refine ⟨fun i => (B i)ᶜ ∩ ⋂ j, L i j ∩ R j i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (cb i).isClosed.isOpen_compl.inter (isOpen_iInter_of_finite fun j =>
      (h i j).1.inter (h j i).2.1)
  · intro i p hp
    exact ⟨disjoint_left.mp (kb i) hp, mem_iInter.mpr fun j =>
      ⟨(h i j).2.2.1 hp, (h j i).2.2.2.1 hp⟩⟩
  · exact fun _ => subset_compl_iff_disjoint_right.mp inter_subset_left
  · intro i j ne
    rw [disjoint_left]
    intro p hi hj
    exact disjoint_left.mp ((h i j).2.2.2.2 ne)
      (mem_iInter.mp hi.2 j).1 (mem_iInter.mp hj.2 i).2

theorem continuous_on_pieces {ι : Type} [Finite ι] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {s : ι → Set X} {f : X → Y}
    (closed : ∀ i, IsClosed (s i)) (cover : ∀ x, ∃ i, x ∈ s i)
    (cont : ∀ i, ContinuousOn f (s i)) : Continuous f :=
  (locallyFinite_of_finite s).continuous (iUnion_eq_univ_iff.mpr cover) closed cont

end Db666.D2Geometry
