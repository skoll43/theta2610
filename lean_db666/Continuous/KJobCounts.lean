import KJobs

/-!
# K2. Uniqueness and size of the workload on Θ(2,6,10)

Projecting the first and third incidences of a job recovers both exterior
vertices. Inside one vertex pair the ordered incidences recover the two
rows used to construct the job. This proves uniqueness without a quadratic
comparison of the generated lists.
-/

namespace Db666.KCompare

open Theta2610Encoder

theorem incidentPairs_nodup (z : Fin 17) : (incidentPairs z).Nodup := by
  revert z
  decide

private theorem nodup_project {α β : Type} {xs : List α} {f : α → List β}
    (key : β → α) (nd : xs.Nodup) (inner : ∀ a, (f a).Nodup)
    (recover : ∀ {a b}, b ∈ f a → key b = a) : (xs.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun a _ => inner a, nd.imp ?_⟩
  intro a a' ne b hb hb'
  exact ne ((recover hb).symm.trans (recover hb'))

private def rows (r : Edge) (z w : Fin 17) : List PairInput :=
  if z < w then
    (incidentPairs z).flatMap fun p => (incidentPairs w).map fun q =>
      ⟨r, p.1, p.2, q.1, q.2⟩
  else []

private theorem rows_vertices {r : Edge} {z w : Fin 17} {p : PairInput}
    (mem : p ∈ rows r z w) : p.p1.2 = z ∧ p.q1.2 = w := by
  unfold rows at mem
  split at mem
  · obtain ⟨a, ha, col⟩ := List.mem_flatMap.mp mem
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp col
    obtain ⟨_, _, _, _, _, rfl⟩ := mem_incidentPairs_iff.mp ha
    obtain ⟨_, _, _, _, _, rfl⟩ := mem_incidentPairs_iff.mp hb
    exact ⟨rfl, rfl⟩
  · contradiction

private theorem rows_nodup (r : Edge) (z w : Fin 17) : (rows r z w).Nodup := by
  unfold rows
  split
  · refine nodup_project (fun p => (p.p1, p.p2)) (incidentPairs_nodup z) ?_ ?_
    · intro a
      apply (incidentPairs_nodup w).map
      intro b b' eq
      exact congrArg (fun p : PairInput => (p.q1, p.q2)) eq
    · intro a p mem
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
      rfl
  · exact List.nodup_nil

theorem jobs_nodup (r : Edge) : (jobs r).Nodup := by
  let vs := (List.finRange 17).filter (KStar.offCut theta2610SimpleGraph r)
  have nd : vs.Nodup := (List.nodup_finRange _).filter _
  change (vs.flatMap fun z => vs.flatMap (rows r z)).Nodup
  refine nodup_project (fun p => p.p1.2) nd ?_ ?_
  · intro z
    exact nodup_project (fun p => p.q1.2) nd (rows_nodup r z) fun h => (rows_vertices h).2
  · intro z p mem
    obtain ⟨w, _, h⟩ := List.mem_flatMap.mp mem
    exact (rows_vertices h).1

/-- Each of the two poles is incident to three distinct cut edges. -/
theorem cut_counts :
    ((List.finRange 18).filter (fun r => touches r 0 || touches r 1)).length = 6 ∧
    ((List.finRange 18).filter (fun r => !(touches r 0 || touches r 1))).length = 12 := by
  decide

set_option maxRecDepth 3000 in
theorem jobs_length (r : Edge) :
    (jobs r).length = if touches r 0 || touches r 1 then 133 else 165 := by
  revert r
  decide

theorem jobs_total : ((List.finRange 18).map (fun r => (jobs r).length)).sum = 2778 := by
  simp only [jobs_length]
  decide

end Db666.KCompare
