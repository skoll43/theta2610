import KEnds
import KTravel
import KPairMatch

/-!
# K §5.3. The integer intersection identity, including all multiple crossings

The visit times order the events on the second chord. Consecutive events
have opposite signs, and the two extreme events determine the boundary
indicators. The four slots used by the SAT sum may be in a different order.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Edge} {r : ℝ}
variable {C : CrossBlocks D} {fn : Assign}

namespace KChord

variable (L M : KChord D e r)

open KIntersection
open scoped Classical

variable (ex : ExactArcs T) (v : L.first.v ≠ M.first.v)
    (B : D.KAdapted e r) (poles : D.Poles) (keep : Agrees 1939 C.bandPrimary fn)
include ex v B poles keep

theorem traversal (ids : Slot → ℕ) :
    ∃ order : List Slot, Traversal (L.pair M C ids) (L.boundary M C v) order ∧
      (order.filter fun i => decide (L.active M fn i)).Pairwise
        (fun i j => L.time M i < L.time M j) := by
  have all (s : Slot) : s ∈ slots := by revert s; decide
  have spec (s : Slot) (_ : s ∈ slots) :
      (L.pair M C ids).events s =
        if L.active M fn s then [D2Pair.sign (L.positive M C s)] else [] := by
    rw [L.pair_events M C ids keep s,L.corrected_sign M C s]
  obtain ⟨order,perm,sorted,trace⟩ := k_travel slots (L.active M fn) (L.time M)
    (L.positive M C) (L.pair M C ids).events (L.indicator M C false) (L.indicator M C true)
    (by decide) (fun _ _ h => L.event_interior M ex v B keep h)
    (fun _ _ h _ _ k ne => L.time_ne M ex v B keep h k ne) spec
    (fun h => L.zero_identity M ex poles v B keep fun s => h s (all s))
    (fun _ _ h gap => L.first_side M ex v B poles keep h fun s => gap s (all s))
    (fun _ _ h gap => L.last_side M ex v B poles keep h fun s => gap s (all s))
    (fun _ _ h _ _ k lt gap => L.consecutive M ex v B keep h k lt fun s => gap s (all s))
  exact ⟨order,⟨perm,trace⟩,sorted⟩

/-- The signed sum indexed in encoder order, including zeros for missed
leg pairs. All factors refer to the stored edge orientations. -/
theorem signed_identity :
    (slots.map fun s =>
      if L.active M fn s then
        D2Pair.sign (L.along s.1) * D2Pair.sign (M.along s.2) *
          D2Pair.sign (C.frames.sign (L.pick s.1).f (M.pick s.2).f)
      else 0).sum =
      ((L.indicator M C false).toNat : ℤ) - (L.indicator M C true).toNat := by
  let ids : Slot → ℕ := fun _ => 0
  obtain ⟨order,tr,_⟩ := L.traversal M ex v B poles keep ids
  have sum := tr.localChanges.telescope
  have perm := tr.complete.flatMap_right (L.pair M C ids).events
  have eq := perm.foldr_eq' (f := Int.add) (fun _ _ _ _ _ => Int.add_left_comm ..) 0
  refine Eq.trans ?_ ((show (slots.flatMap (L.pair M C ids).events).sum =
    (order.flatMap (L.pair M C ids).events).sum from eq.symm).trans sum)
  generalize slots = ss
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.sum_append,ih,
      L.pair_events M C ids keep s]
    split <;> simp

theorem integer_terms (first : ℕ) {g : Assign} (fixed : Agrees 1939 fn g)
    (gates : D2Pair.Defined g ((L.input M).gates first)) :
    total g ((L.input M).terms first) =
      ((L.indicator M C false).toNat : ℤ) - (L.indicator M C true).toNat := by
  obtain ⟨order,tr,_⟩ := L.traversal M ex v B poles keep ((L.input M).andId first)
  rw [← L.pair_gates M C first] at gates
  have count := integer_intersection tr
    (L.pair_readings M C ((L.input M).andId first) keep) fixed gates
  rw [L.pair_terms M C first] at count
  exact count

end KChord
end Db666.D2Geometry
