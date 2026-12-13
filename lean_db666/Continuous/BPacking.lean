import Db666Verify.Theta2610CubeCover293

/-!
# A lower bound on cube covers

If each listed assignment satisfies some cube and no cube covers two
of these assignments, each assignment requires a separate cube.
-/

namespace Db666.ThetaT.LBatch.B

theorem packing_bound {xs : List Nat} {cs : List Clause} {val : Nat → Assign}
    (apart : xs.Pairwise (fun x y => ∀ c ∈ cs,
      cubeSat (val x) c = true → cubeSat (val y) c = true → False))
    (hits : ∀ x ∈ xs, ∃ c ∈ cs, cubeSat (val x) c = true) :
    xs.length ≤ cs.length := by
  induction xs generalizing cs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨separate, rest⟩ := List.pairwise_cons.mp apart
    obtain ⟨c, hc, hx⟩ := hits x List.mem_cons_self
    have smaller : xs.length ≤ (cs.erase c).length := by
      apply ih (rest.imp fun h d hd => h d (List.mem_of_mem_erase hd))
      intro y hy
      obtain ⟨d, hd, hit⟩ := hits y (List.mem_cons_of_mem _ hy)
      have ne : d ≠ c := fun eq => separate y hy c hc hx (eq ▸ hit)
      exact ⟨d, (List.mem_erase_of_ne ne).mpr hd, hit⟩
    rw [List.length_erase_of_mem hc] at smaller
    have pos := List.length_pos_of_mem hc
    rw [List.length_cons]
    omega

end Db666.ThetaT.LBatch.B
