import R3Base
import KContact
import D2ContinuousMesh

/-!
# Reidemeister III. Connectivity away from three chosen edges

The full remaining edges belong to a single path component because every
pair meets. At either endpoint of any chosen edge, a second incident
edge exists. It cannot be one of the two other chosen edges, since those
meet the chosen edge in its interior.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open Theta2610Encoder D2Geometry D2Plane D2Incidence ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} (A : PlaneFamily P)
variable {t : Triple} {e f x y : Edge} {U : Set Plane}

def drawing (A : PlaneFamily P) : Set Plane := ⋃ e, range (A.path e)

def Triple.Outside (t : Triple) (e : Edge) : Prop := e ≠ t.a ∧ e ≠ t.b ∧ e ≠ t.c

def remainder (A : PlaneFamily P) (t : Triple) : Set Plane :=
  {z | ∃ e, t.Outside e ∧ z ∈ range (A.path e)}

theorem remainder_mem (h : t.Outside e) (i : I) : A.path e i ∈ remainder A t :=
  ⟨e, h, i, rfl⟩

theorem remainder_subset (t : Triple) : remainder A t ⊆ drawing A := by
  rintro z ⟨e, _, hit⟩
  exact mem_iUnion.mpr ⟨e, hit⟩

theorem along_edge (e : Edge) (i j : I) (inside : ∀ r ∈ uIcc i j, A.path e r ∈ U) :
    JoinedIn U (A.path e i) (A.path e j) := by
  refine ⟨⟨⟨A.path e ∘ chordTime i j, (A.continuous e).comp (chordTime_continuous i j)⟩,
    ?_, ?_⟩, fun r => inside _ (chordTime_mem i j r)⟩ <;> simp

theorem remainder_connected (t : Triple) : IsPathConnected (remainder A t) := by
  have any : ∃ e, t.Outside e := by
    have one : t.Outside 0 ∨ t.Outside 1 ∨ t.Outside 2 ∨ t.Outside 3 := by
      simp only [Triple.Outside, ne_eq, Fin.ext_iff]
      omega
    rcases one with h | h | h | h <;> exact ⟨_, h⟩
  apply isPathConnected_iff.mpr
  obtain ⟨e, he⟩ := any
  refine ⟨⟨_, remainder_mem A he 0⟩, ?_⟩
  rintro _ ⟨f, hf, i, rfl⟩ _ ⟨g, hg, j, rfl⟩
  by_cases same : f = g
  · subst g
    exact along_edge A f i j fun k _ => remainder_mem A hf k
  have left := along_edge A f i (P.kTime f g same) fun k _ => remainder_mem A hf k
  have right := along_edge A g (P.kTime g f (Ne.symm same)) j fun k _ => remainder_mem A hg k
  rw [A.path_eq.mpr (P.kTime_symm same)] at left
  exact left.trans right

/-- The two entries are witnesses of the degree bound at each endpoint.
The finite check concerns the graph alone. -/
private theorem neighbors (e : Edge) :
    (∃ f : Edge, e ≠ f ∧ Incident theta2610SimpleGraph f (theta2610SimpleGraph.endpoints e).1) ∧
    (∃ f : Edge, e ≠ f ∧ Incident theta2610SimpleGraph f (theta2610SimpleGraph.endpoints e).2) := by
  unfold Incident
  revert e
  decide

theorem endpoint_in_remainder (hx : Cross e x) (hy : Cross e y)
    (rest : ∀ d : Edge, d ≠ e → d ≠ x → d ≠ y → t.Outside d)
    {s : I} (endpt : s = 0 ∨ s = 1) : A.path e s ∈ remainder A t := by
  have neighbor : ∃ f : Edge, ∃ ne : e ≠ f, P.kTime e f ne = s := by
    rcases endpt with rfl | rfl
    · obtain ⟨f, ne, inc⟩ := (neighbors e).1
      exact ⟨f, ne, (P.kTime_zero_iff ne).mpr inc⟩
    · obtain ⟨f, ne, inc⟩ := (neighbors e).2
      exact ⟨f, ne, (P.kTime_one_iff ne).mpr inc⟩
  obtain ⟨f, ne, ht⟩ := neighbor
  have no : ¬ Cross e f := by
    intro h
    have interior := (P.kTime_interior_iff ne).mpr h
    rw [ht] at interior
    rcases endpt with rfl | rfl
    · exact (lt_irrefl _) interior.1
    · exact (lt_irrefl _) interior.2
  have outside := rest f ne.symm (fun eq => no (eq.symm ▸ hx)) (fun eq => no (eq.symm ▸ hy))
  rw [← ht, A.path_eq.mpr (P.kTime_symm ne)]
  exact remainder_mem A outside _

end Db666.R3
