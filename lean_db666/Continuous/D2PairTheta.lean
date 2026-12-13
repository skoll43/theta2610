import D2PairCompilation
import D2PairXNOR

/-!
# D2-06. The complete chord-only D2 block on the concrete sphere

The input assignment can already satisfy a prefix using the reserved
variables. It need only agree with the drawing on the primary variables.
The geometric construction of such a prefix for K is a separate problem.
-/

open Set Topology
open scoped unitInterval

namespace Db666.D2Geometry.Concrete

open D2Plane D2Incidence D2ThetaRotation ContinuousCrossingOrder Theta2610Encoder KSignedSum

variable {T : TopologicalS2Thrackle model theta2610SimpleGraph}

/-- All chord-only clauses, in the order in which the encoder generates
them. This works for any list of cuts and any starting variable above
the primary variables. -/
theorem theta_pairs (A : PlaneFamily (parameters T)) (rot : theta2610RotOf T = .rot1)
    (poles : (A.system (exactArcs T)).TurnPoles (extractTheta2610PoleBits T).1) :
    let mirror := (extractTheta2610PoleBits T).1
    let primary := A.continuousPrimary (exactArcs T) (alternating A)
    (∀ d : Fin 36, T.origSigmaFin d = nextDart mirror d) ∧
    orderCNF.eval primary = true ∧
    ∀ (cuts : List PairFamily.ThetaCut) (first : ℕ), 1939 ≤ first →
      ∀ fn : Assign, Agrees 1939 primary fn → ∀ old : CNF,
        (∀ k ∈ old, ∀ l ∈ k, l.var < first) → old.eval fn = true →
        let out := PairFamily.run mirror cuts first
        ∃ g : Assign, Agrees first fn g ∧ (old ++ out.cnf).eval g = true ∧
          first ≤ out.next ∧ ∀ k ∈ old ++ out.cnf, ∀ l ∈ k, l.var < out.next := by
  obtain ⟨turns,orders,redraw⟩ := theta A rot poles
  obtain ⟨R,_,D,_,_,_,C,eq,ρ,δ,pos,_,marks⟩ := redraw 1 one_pos
  obtain ⟨L⟩ := marked_chord_table R.exact (marks δ pos le_rfl)
  refine ⟨turns,orders,fun cuts first base fn keep old below sat => ?_⟩
  exact L.pairs_extend (mirror := (extractTheta2610PoleBits T).1) rfl cuts first base fn
    (by rw [eq]; exact keep) old below sat

/-- The archived orientation uses the unreflected rotation lists and
starts immediately after variable 49770. This executable definition is
also the one compared with the archived DIMACS in CheckD2Pairs. -/
def archivedPairs : CNF := (PairFamily.run false (PairFamily.archivedCuts false) 49771).cnf

theorem theta_archived_pairs (A : PlaneFamily (parameters T)) (rot : theta2610RotOf T = .rot1)
    (poles : (A.system (exactArcs T)).TurnPoles (extractTheta2610PoleBits T).1)
    (orientation : (extractTheta2610PoleBits T).1 = false) :
    let primary := A.continuousPrimary (exactArcs T) (alternating A)
    ∀ fn : Assign, Agrees 1939 primary fn → ∀ old : CNF,
      (∀ k ∈ old, ∀ l ∈ k, l.var < 49771) → old.eval fn = true →
      ∃ g : Assign, Agrees 49771 fn g ∧ (old ++ archivedPairs).eval g = true := by
  intro primary fn keep old below sat
  obtain ⟨g,agree,ok,_⟩ := (theta_pairs A rot poles).2.2 (PairFamily.archivedCuts false)
    49771 (by decide) fn keep old below sat
  rw [orientation] at ok
  exact ⟨g,agree,ok⟩

/-- In particular the order clauses require no additional prefix
hypothesis. The intervening IDs can be given arbitrary values. -/
theorem theta_order_pairs (A : PlaneFamily (parameters T)) (rot : theta2610RotOf T = .rot1)
    (poles : (A.system (exactArcs T)).TurnPoles (extractTheta2610PoleBits T).1)
    (orientation : (extractTheta2610PoleBits T).1 = false) :
    let primary := A.continuousPrimary (exactArcs T) (alternating A)
    ∃ g : Assign, Agrees 49771 primary g ∧ (orderCNF ++ archivedPairs).eval g = true :=
  theta_archived_pairs A rot poles orientation _ (fun _ _ => rfl) orderCNF
    (fun k hk l hl => (orderCNF_bounded k hk l hl).trans_le (by decide))
    (theta_pairs A rot poles).2.1

end Db666.D2Geometry.Concrete
