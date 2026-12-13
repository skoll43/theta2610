import C26Targets

/-! A refutation may work on the original database, or on the database
with the derived cut appended before the cube units. The checker binds
each proof to the chosen layout and the original block number. -/

namespace Db666.ThetaT.LBatch.C26

/-- On the present 63 blocks the new clause is already forced by the units.
This is checked independently of the LRAT derivation. -/
theorem redundant {a : Assign} (h : B.Covers blocks a) : cut.eval a = true := by
  have apart : (blocks.all (B.clash unitCube)) = true := by decide +kernel
  obtain ⟨c,mem,hc⟩ := h
  exact Reuse.blocking_sat fun hu =>
    B.clash_sound (List.all_eq_true.mp apart c mem) hu hc

def base (learn : Bool) (ws : List TCutWitness) : FastClauseDB :=
  if learn then (generated ws).push (some cut) else generated ws

theorem base_sat {ws : List TCutWitness} {a : Assign}
    (old : fastDbEval a (generated ws)) (learned : cut.eval a = true)
    (learn : Bool) : fastDbEval a (base learn ws) := by
  cases learn
  · exact old
  intro k c got
  change ((generated ws).push (some cut))[k]? = some (some c) at got
  rw [Array.getElem?_push] at got
  split at got
  · have h : cut = c := Option.some.inj (Option.some.inj got)
    exact h ▸ learned
  · exact old k c got

def accepted (learn : Bool) (ws : List TCutWitness) (files : Files) : Bool :=
  verifyAllTCuts graphs ws &&
    blocks.all (fun c => leafOK (base learn ws) c (files (blockId c)))

/-- Refutations may differ in which T cuts they include and whether they use
the new row. Covering all relevant assignments is sufficient. -/
def Refuted (cs : List Clause) : Prop :=
  ∀ c ∈ cs, ∃ (learn : Bool) (ws : List TCutWitness),
    verifyAllTCuts graphs ws = true ∧
      ∀ a, ¬ fastDbEval a (appendCubeUnitsFast (base learn ws) c)

theorem refuted_of_files {learn : Bool} {ws : List TCutWitness} {files : Files}
    (ok : accepted learn ws files = true) : Refuted blocks := by
  obtain ⟨cuts,rest⟩ := Bool.and_eq_true_iff.mp ok
  exact fun c hc => ⟨learn,ws,cuts,leafOK_sound (List.all_eq_true.mp rest c hc)⟩

end Db666.ThetaT.LBatch.C26
