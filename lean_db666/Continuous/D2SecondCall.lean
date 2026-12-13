import D2ChordEncoding

/-!
# D2-05. The operands of in_arc_e2_pt

The two optional signed literals distinguish corner ports from banks.
The vertex order is supplied once for the cut and is read only on a
corner/corner call. The comparison along the arm is used only on two
banks of distinct edges.
-/

namespace Db666.D2Geometry

open D2Incidence Theta2610Encoder KSignedSum D2Orientation

structure SecondCall where
  f : Edge
  a : Option Lit
  g : Edge
  b : Option Lit
  deriving DecidableEq

namespace SecondCall

variable (p : SecondCall) (c : Cut theta2610SimpleGraph) (idx : Edge → Fin 18)

/-- The key retains the caller's (f,g), but the comparison asks whether
the crossing of g comes before the crossing of f. -/
def ord : Lit := ordAlong c.e2 (bandForward c c.e2) p.g p.f

def gated : Bool := p.a.isSome && p.b.isSome && decide (p.g ≠ p.f)

def bit (z : ℕ) : Bit :=
  (D2Intervals.query .e2 (decide (p.g = p.f)) (idx p.f) (idx p.g)
    p.a p.b (p.ord c) ⟨z,true⟩).1

def cnf (z : ℕ) : CNF :=
  (D2Intervals.query .e2 (decide (p.g = p.f)) (0 : Fin 18) 0 p.a p.b (p.ord c) ⟨z,true⟩).2

theorem query_eq (z : ℕ) :
    D2Intervals.query .e2 (decide (p.g = p.f)) (idx p.f) (idx p.g)
      p.a p.b (p.ord c) ⟨z,true⟩ = (p.bit c idx z,p.cnf c z) := by
  unfold bit cnf
  cases p.a <;> cases p.b <;> cases decide (p.g = p.f) <;> rfl

theorem gate_iff : p.gated = true ↔ ∃ a b, p.a = some a ∧ p.b = some b ∧ p.g ≠ p.f := by
  simp [gated, Option.isSome_iff_exists, and_assoc]

theorem gate (h : p.gated = true) (z : ℕ) :
    p.bit c idx z = .lit ⟨z,true⟩ ∧
      ∃ a b, p.a = some a ∧ p.b = some b ∧
        p.cnf c z = D2Intervals.bankCNF .e2 a b (p.ord c) ⟨z,true⟩ := by
  obtain ⟨a,b,ha,hb,ne⟩ := p.gate_iff.mp h
  exact ⟨by simp [bit,ha,hb,ne,D2Intervals.query],
    a,b,ha,hb,by simp [cnf,ha,hb,ne,D2Intervals.query]⟩

theorem direct (h : p.gated = false) (z : ℕ) :
    p.cnf c z = [] ∧ p.bit c idx z = p.bit c idx 0 := by
  unfold gated at h
  unfold cnf bit
  cases ha : p.a <;> cases hb : p.b <;> by_cases ne : p.g = p.f <;>
    simp [ha,hb,ne,D2Intervals.query] at h ⊢

theorem cnf_length (z : ℕ) : (p.cnf c z).length = if p.gated then 6 else 0 := by
  cases h : p.gated with
  | false => rw [(p.direct c (fun _ => 0) h z).1]; rfl
  | true =>
    obtain ⟨_,_,_,_,eq⟩ := (p.gate c (fun _ => 0) h z).2
    rw [eq]; rfl

/-- This branch does not assert anything about the queried bank b. The
promise that it is the opposite port belongs to the caller. -/
theorem same {f : Edge} (a b : Lit) (z : ℕ) :
    let x : SecondCall := ⟨f,some a,f,some b⟩
    x.bit c idx z = .lit a.neg ∧ x.cnf c z = [] ∧ x.gated = false := by
  simp [bit,cnf,gated,D2Intervals.query]

end SecondCall
end Db666.D2Geometry
