import LDirect
import LSparse
import LShort
import LPair
import L18
import L21
import L22
import L36
import L40
import L41
import L48
import L53
import L55
import L58
import L59
import L61
import L64
import L76
import L77
import L79
import L80
import L83
import L102
import L106
import L107
import L108
import L111
import L124
import L125
import L126
import L127
import L130
import L151
import L248
import L262

/-! The actual leaf data are kept separate from the general cover argument. -/

namespace Db666.ThetaT.LBatch

def certificates : Batch :=
  [leaf17, leaf227, leaf230, leaf216, leaf225, leaf74, leaf75, leaf65, leaf18, leaf21, leaf22, leaf36, leaf40, leaf41, leaf48, leaf53, leaf55, leaf58, leaf59, leaf61, leaf64, leaf76, leaf77, leaf79, leaf80, leaf83, leaf102, leaf106, leaf107, leaf108, leaf111, leaf124, leaf125, leaf126, leaf127, leaf130, leaf151, leaf248, leaf262]

theorem checked : certificates.all Certificate.valid = true := by
  simp only [certificates, List.all_cons, List.all_nil, Bool.true_and,
    valid17, valid227, valid230, valid216, valid225, valid74, valid75, valid65, valid18, valid21, valid22, valid36, valid40, valid41, valid48, valid53, valid55, valid58, valid59, valid61, valid64, valid76, valid77, valid79, valid80, valid83, valid102, valid106, valid107, valid108, valid111, valid124, valid125, valid126, valid127, valid130, valid151, valid248, valid262]

def pending : List Item := remaining liveTree certificates

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem partition :
    certificates.length = 39 ∧
    (certificates.map (fun c => c.item.1)).Nodup ∧
    (certificates.all (fun c => liveTree.contains c.item)) = true ∧
    pending.length = 173 ∧
    (pending.map Prod.fst).Nodup ∧
    pending = (Core.left.filter fun p => !(covered certificates p)) := by
  decide +kernel

/-- This fixed input condition refers only to the generated base plus six
kernel-verified cuts. It is independent of the 119449-witness archive. -/
def inputsOK : Bool := present certificates sparse

theorem sparse_survivor {a : Assign} (found : inputsOK = true)
    (base : ThetaSym.fullPrefix.eval a = true) (parity : SatisfiesAllTris a graphs) :
    ∃ item ∈ pending, cubeSat a item.2 = true :=
  sparse_cover direct_cover checked found base parity

theorem survivor {ws : List TCutWitness} {a : Assign}
    (found : present certificates (generated ws) = true) (sat : fastDbEval a (generated ws)) :
    ∃ item ∈ pending, fastDbEval a (appendCubeUnitsFast (generated ws) item.2) :=
  live direct_cover checked found sat

theorem unsat {ws : List TCutWitness}
    (found : present certificates (generated ws) = true)
    (rest : ∀ item ∈ pending, ∀ a, ¬ fastDbEval a (appendCubeUnitsFast (generated ws) item.2)) :
    ∀ a, ¬ fastDbEval a (generated ws) := by
  intro a sat
  obtain ⟨item,mem,yes⟩ := survivor found sat
  exact rest item mem a yes

def accepted (ws : List TCutWitness) (files : Files) : Bool :=
  verifyAllTCuts graphs ws &&
    let db := generated ws
    present certificates db && pending.all (fun p => leafOK db p.2 (files p.1))

theorem accepted_unsat {ws : List TCutWitness} {files : Files}
    (ok : accepted ws files = true) :
    verifyAllTCuts graphs ws = true ∧ ∀ a, ¬ fastDbEval a (generated ws) := by
  obtain ⟨cuts,check⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨found,rest⟩ := Bool.and_eq_true_iff.mp check
  exact ⟨cuts, unsat found fun item h => leafOK_sound (List.all_eq_true.mp rest item h)⟩

end Db666.ThetaT.LBatch
