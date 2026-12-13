import CReuse
import C26Seed
import C26Frontier

/-! Match the actual five source units against the current catalogue.
Stable block IDs are the original one-based positions, including the gap at 26. -/

namespace Db666.ThetaT.LBatch.C26

open D2Geometry SphereReduction KSignedSum Theta2610Encoder

def cut : Clause := Reuse.blocking unitCube

def blockId (c : Clause) : Nat := B.blocks.idxOf c + 1

theorem signs : unitCube = B.shared ∧ Reuse.Primary unitCube ∧
    cut = [posLit 19, negLit 96, posLit 28, negLit 5, posLit 14] := by
  exact ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem matched :
    B.blocks.filter (fun c => Reuse.extendsCube c unitCube) = [B.pair] ∧
    W.remaining.filter (fun p => Reuse.extendsCube p.2 unitCube) = [B.left97,B.right117] := by
  decide +kernel

theorem catalogue :
    blocks.map blockId = (List.range 64 |>.map (· + 1) |>.erase 26) ∧
    blockId B.pair = 26 := by decide +kernel

theorem targets (bad : Reuse.Excluded unitCube) :
    Reuse.Excluded B.pair ∧ Reuse.Excluded B.left97.2 ∧ Reuse.Excluded B.right117.2 := by
  have all := Reuse.cover (proved := [unitCube])
    (targets := [B.pair, B.left97.2, B.right117.2])
    (by intro c hc; obtain rfl := List.mem_singleton.mp hc; exact @bad) (by decide +kernel)
  exact ⟨all _ (by simp), all _ (by simp), all _ (by simp)⟩

theorem restrict (bad : Reuse.Excluded unitCube)
    {U : Drawing} {chart : R3.Chart U} (ready : ThetaSym.Ready chart)
    (parity : SatisfiesAllTris (primaryAssign (R3.read chart)) graphs) {a : Assign}
    (keep : Agrees 1939 (primaryAssign (R3.read chart)) a)
    (sat : ThetaSym.fullPrefix.eval a = true) :
    cut.eval a = true ∧ (∃ p ∈ remaining, cubeSat a p.2 = true) ∧ B.Covers blocks a :=
  ⟨Reuse.blocking_sat (bad ready parity keep),
    narrow (W.survivor ready parity keep sat) (bad ready parity keep)⟩

end Db666.ThetaT.LBatch.C26
