import Db666Verify.KIntersection
import Mathlib.Topology.Path

/-!
# K §4. Chronological traversal of the active crossings

The candidate list can also contain inactive pairs. Sort by time, then
drop the inactive entries for the proof of the side changes. Their empty
event lists let us restore the full permutation in the conclusion.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Pair (SideTrace sign)

namespace KTravel

variable {ι : Type}

/-- Distinctness of the times is required only among the active slots. -/
theorem chronological (slots : List ι) (active : ι → Prop) [DecidablePred active]
    (time : ι → I) (nd : slots.Nodup)
    (distinct : ∀ i ∈ slots, active i → ∀ j ∈ slots, active j → i ≠ j → time i ≠ time j) :
    ∃ order : List ι, order.Perm slots ∧
      (order.filter fun i => decide (active i)).Pairwise (fun i j => time i < time j) := by
  let cmp (i j : ι) := decide (time i ≤ time j)
  have perm := slots.mergeSort_perm cmp
  have sorted := List.pairwise_mergeSort (le := cmp)
    (fun _ _ _ ij jk => decide_eq_true ((of_decide_eq_true ij).trans (of_decide_eq_true jk)))
    (fun i j => by simpa [cmp] using le_total (time i) (time j)) slots
  refine ⟨_, perm, List.pairwise_filter.mpr ?_⟩
  have diff : (slots.mergeSort cmp).Pairwise (· ≠ ·) := perm.symm.nodup nd
  refine (sorted.and diff).imp_of_mem ?_
  intro i j hi hj pair ai aj
  exact (of_decide_eq_true pair.1).lt_of_ne
    (distinct i (perm.mem_iff.mp hi) (of_decide_eq_true ai)
      j (perm.mem_iff.mp hj) (of_decide_eq_true aj) pair.2)

theorem filter_events (active : ι → Prop) [DecidablePred active]
    (events : ι → List Int) (order : List ι)
    (skip : ∀ i ∈ order, ¬active i → events i = []) :
    order.flatMap events = (order.filter fun i => decide (active i)).flatMap events := by
  induction order with
  | nil => rfl
  | cons i rest ih =>
    have tail := ih fun j hj => skip j (List.mem_cons_of_mem i hj)
    by_cases hi : active i
    · simp only [List.filter_cons, decide_eq_true hi, ↓reduceIte, List.flatMap_cons, ← tail]
    · simp [hi, skip i List.mem_cons_self hi, ← tail]

private theorem flip {side final : Bool} {xs : List Int}
    (tail : SideTrace (!side) xs final) : SideTrace side (sign side :: xs) final := by
  cases side
  · exact .negative tail
  · exact .positive tail

/-- The unvisited slots are precisely the active ones strictly beyond
the current parameter. After a crossing the outgoing side becomes the
new initial side for this suffix. -/
private theorem after (slots : List ι) (active : ι → Prop) (time : ι → I)
    (positive : ι → Bool) (events : ι → List Int) (final : Bool)
    (spec : ∀ i ∈ slots, active i → events i = [sign (positive i)])
    (last : ∀ i ∈ slots, active i → (∀ k ∈ slots, active k → time k ∉ Ioo (time i) 1) →
      (!positive i) = final)
    (step : ∀ i ∈ slots, active i → ∀ j ∈ slots, active j → time i < time j →
      (∀ k ∈ slots, active k → time k ∉ Ioo (time i) (time j)) → (!positive i) = positive j)
    (rest : List ι) (lo : I) (side : Bool)
    (sorted : rest.Pairwise (fun i j => time i < time j))
    (mem : ∀ i, i ∈ rest ↔ i ∈ slots ∧ active i ∧ lo < time i)
    (none : (∀ k ∈ slots, active k → time k ∉ Ioo lo 1) → side = final)
    (next : ∀ i ∈ slots, active i → lo < time i →
      (∀ k ∈ slots, active k → time k ∉ Ioo lo (time i)) → side = positive i) :
    SideTrace side (rest.flatMap events) final := by
  induction rest generalizing lo side with
  | nil =>
    have eq := none fun k hk ak mid => List.not_mem_nil ((mem k).mpr ⟨hk, ak, mid.1⟩)
    rw [eq]
    exact .same _
  | cons i tail ih =>
    obtain ⟨leading, order⟩ := List.pairwise_cons.mp sorted
    obtain ⟨hi, ai, li⟩ := (mem i).mp List.mem_cons_self
    have eq : side = positive i := by
      apply next i hi ai li
      intro k hk ak mid
      rcases List.mem_cons.mp ((mem k).mpr ⟨hk, ak, mid.1⟩) with rfl | h
      · exact lt_irrefl _ mid.2
      · exact (leading k h).not_ge mid.2.le
    have rem (k : ι) : k ∈ tail ↔ k ∈ slots ∧ active k ∧ time i < time k := by
      constructor
      · intro h
        obtain ⟨hk, ak, _⟩ := (mem k).mp (List.mem_cons_of_mem i h)
        exact ⟨hk, ak, leading k h⟩
      · rintro ⟨hk, ak, lt⟩
        exact (List.mem_cons.mp ((mem k).mpr ⟨hk, ak, li.trans lt⟩)).resolve_left
          (fun e => lt.ne' (congrArg time e))
    rw [eq, List.flatMap_cons, spec i hi ai, List.singleton_append]
    exact flip (ih (time i) (!positive i) order rem (last i hi ai) (step i hi ai))

end KTravel

/-- Reading the crossing signs along an arc yields the signed trace from
the initial to the final side. No assumption about inactive times or
signs is needed. -/
theorem k_travel {ι : Type} (slots : List ι) (active : ι → Prop) [DecidablePred active]
    (time : ι → I) (positive : ι → Bool) (events : ι → List Int) (initial final : Bool)
    (nd : slots.Nodup) (interior : ∀ i ∈ slots, active i → time i ∈ Ioo (0 : I) 1)
    (distinct : ∀ i ∈ slots, active i → ∀ j ∈ slots, active j → i ≠ j → time i ≠ time j)
    (spec : ∀ i ∈ slots, events i = if active i then [sign (positive i)] else [])
    (empty : (∀ i ∈ slots, ¬active i) → initial = final)
    (first : ∀ i ∈ slots, active i → (∀ k ∈ slots, active k → time k ∉ Ioo 0 (time i)) →
      initial = positive i)
    (last : ∀ i ∈ slots, active i → (∀ k ∈ slots, active k → time k ∉ Ioo (time i) 1) →
      (!positive i) = final)
    (step : ∀ i ∈ slots, active i → ∀ j ∈ slots, active j → time i < time j →
      (∀ k ∈ slots, active k → time k ∉ Ioo (time i) (time j)) → (!positive i) = positive j) :
    ∃ order : List ι, order.Perm slots ∧
      (order.filter fun i => decide (active i)).Pairwise (fun i j => time i < time j) ∧
      SideTrace initial (order.flatMap events) final := by
  obtain ⟨order, perm, sorted⟩ := KTravel.chronological slots active time nd distinct
  refine ⟨order, perm, sorted, ?_⟩
  rw [KTravel.filter_events active events order
    (fun i hi off => (spec i (perm.mem_iff.mp hi)).trans (ite_eq_right off))]
  refine KTravel.after slots active time positive events final
    (fun i hi ai => (spec i hi).trans (ite_eq_left ai)) last step _ 0 initial sorted ?_ ?_
    (fun i hi ai _ => first i hi ai)
  · intro i
    rw [List.mem_filter, perm.mem_iff, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1, h.2, (interior i h.1 h.2).1⟩, fun h => ⟨h.1, h.2.1⟩⟩
  · exact fun gap => empty fun i hi ai => gap i hi ai (interior i hi ai)

end Db666.D2Geometry
