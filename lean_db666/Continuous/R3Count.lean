import R3Requests

/-!
# Number of triples and blocker tests

The three nested loops are disjoint by their coordinates. On each
side the independent edges are distinct, and precisely the two other
edges of the triple must be removed before counting possible blockers.
-/

namespace Db666.R3

open Theta2610Encoder

private theorem indep_nodup (e : Edge) : (independentEdges e).Nodup :=
  (List.nodup_finRange _).filter _

theorem triples_nodup : triples.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    apply List.nodup_flatMap.mpr
    constructor
    · intro b _
      exact ((indep_nodup a).filter _).map fun _ _ h => congrArg Triple.c h
    · apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp ((indep_nodup a).filter _))
      intro b b' ne
      apply List.disjoint_left.mpr
      intro t h h'
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
      obtain ⟨c', _, eq⟩ := List.mem_map.mp h'
      exact ne (congrArg Triple.b eq.symm)
  · apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange 18))
    intro a a' ne
    apply List.disjoint_left.mpr
    intro t h h'
    obtain ⟨_, _, hb⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    obtain ⟨_, _, hb'⟩ := List.mem_flatMap.mp h'
    obtain ⟨_, _, eq⟩ := List.mem_map.mp hb'
    exact ne (congrArg Triple.a eq.symm)

theorem requests_length : requests.length = 508 := by
  rw [requests, List.length_map, triples_length]

private theorem testsOn_length {e x y : Edge} (hx : Cross e x) (hy : Cross e y)
    (ne : x ≠ y) : (testsOn e x y).length = (independentEdges e).length - 2 := by
  have nd := indep_nodup e
  have ymem := (mem_independentEdges e y).mpr hy
  have xmem := (List.mem_erase_of_ne ne).mpr ((mem_independentEdges e x).mpr hx)
  have eq : others e x y = ((independentEdges e).erase y).erase x := by
    rw [(nd.erase y).erase_eq_filter, nd.erase_eq_filter, List.filter_filter]
    apply List.filter_congr
    intro f _
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true, bne_iff_ne, bne_iff_ne]
  rw [testsOn, List.length_map, eq, List.length_erase_of_mem xmem,
    List.length_erase_of_mem ymem]
  omega

/-- The six edges incident to poles each have one fewer possible blocker
than the other twelve. The finite check below certifies the shortcut. -/
def sideCount (e : Edge) : Nat :=
  if e.val ≤ 2 ∨ e.val = 7 ∨ e.val = 8 ∨ e.val = 17 then 12 else 13

theorem sideCount_eq (e : Edge) : sideCount e = (independentEdges e).length - 2 := by
  revert e
  decide

theorem request_tests_length {t : Triple} (ht : t.Valid) :
    (request t).tests.length = sideCount t.a + sideCount t.b + sideCount t.c := by
  obtain ⟨ab, bc, hab, hac, hbc⟩ := ht
  have symm : ∀ {e f : Edge}, Cross e f → Cross f e :=
    fun {e f} h => (theta2610SimpleGraph.mustCross_symm f e).trans h
  simp only [request, List.length_append, testsOn_length hab hac bc.ne,
    testsOn_length (symm hab) hbc (ab.trans bc).ne,
    testsOn_length (symm hac) (symm hbc) ab.ne, sideCount_eq]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem total :
    (triples.map fun t => sideCount t.a + sideCount t.b + sideCount t.c).sum = 19348 := by
  decide

theorem requests_tests_length : (requests.map fun r => r.tests.length).sum = 19348 := by
  rw [requests, List.map_map]
  exact (congrArg List.sum (List.map_congr_left (fun t m =>
    request_tests_length ((mem_triples t).mp m)))).trans total

end Db666.R3
