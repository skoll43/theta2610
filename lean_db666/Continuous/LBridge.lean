import LParts
import LKPos
import LTransfer
import LCounts

/-!
# Eliminating the input condition for the 39 local refutations

One extension of the primary assignment comes from the original full
compiler. A second one satisfies the common table of all requested rows.
Both extensions have the same truth values for every certified cube.
-/

namespace Db666.ThetaT.LBatch

open D2Geometry SphereReduction Theta2610Encoder KCompare KSignedSum

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
theorem cut_match : cutSource = kRows := beq_iff_eq.mp (by decide +kernel)

theorem verified_prefix :
    Span archivedPrefix 0 324141 (orderSource ++ cutSource ++ pairSource) ∧
      prefixNext false (PairFamily.archivedCuts false) = 63593 :=
  initial_blocks (by rw [cut_match]; exact kPos)

/-- A separate conditional lemma about historical numbering. The geometric
reduction below does not require either of these computational equalities. -/
theorem inputsOK_of_claw_layout (pos : Span K13.added 324141 445549 spokeSource)
    (cursor : K13.afterK13 = 83783) : inputsOK = true :=
  historical_index verified_prefix.1 pos cursor

theorem ready_sources {U : Drawing} {B : R3.Chart U} (h : ThetaSym.Ready B)
    (parity : SatisfiesAllTris (primaryAssign (R3.read B)) graphs) :
    ∃ g, Agrees 1939 (primaryAssign (R3.read B)) g ∧ dbEval g sourceRows = true := by
  obtain ⟨s,both⟩ := chart_both h.1
  have base : PrefixModel (primaryAssign (R3.read B)) :=
    (B.prefix_of_first (Concrete.exactArcs U) (Concrete.alternating B) h.1).2
  refine extend_sources verified_prefix.1 verified_prefix.2 ?_ base h.2.2 parity
  intro f keep
  rw [spoke_match]
  exact claw_sat both f keep

theorem survivor_of_ready {U : Drawing} {B : R3.Chart U} (h : ThetaSym.Ready B)
    (parity : SatisfiesAllTris (primaryAssign (R3.read B)) graphs) {a : Assign}
    (keep : Agrees 1939 (primaryAssign (R3.read B)) a)
    (sat : ThetaSym.fullPrefix.eval a = true) :
    ∃ p ∈ pending, cubeSat a p.2 = true := by
  obtain ⟨b,agrees,rows⟩ := ready_sources h parity
  exact transfer references sat rows (fun i hi => (agrees i hi).trans (keep i hi).symm)

/-- Future certificates may use any verified batch of triangle cuts. -/
def pendingFiles (ws : List TCutWitness) (files : Files) : Bool :=
  verifyAllTCuts graphs ws &&
    pending.all (fun p => leafOK (generated ws) p.2 (files p.1))

end Db666.ThetaT.LBatch
