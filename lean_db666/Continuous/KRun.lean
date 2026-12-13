import KFamily
import KAsk
import KInitial

/-!
# K. Extending an assignment through the complete family of cuts

A comparison cache is local to one cut. The increasing cursor protects
the clauses of every preceding call, including those of earlier cuts.
-/

namespace Db666.KCompare

open Theta2610Encoder KSignedSum

def StepExtends (m : Bool) (r : Edge) (pat : Pattern) (p : PairInput) : Prop :=
  ∀ st : PortState, ∀ fn : Assign, st.Sound m r pat fn →
    let out := st.step m p
    ∃ g : Assign, Agrees st.next fn g ∧ out.state.Sound m r pat g ∧
      out.cnf.eval g = true ∧ st.next ≤ out.state.next ∧ ClausesBelow out.state.next out.cnf

private theorem chain {i j : Nat} {fn g h : Assign} (left : Agrees i fn g)
    (le : i ≤ j) (right : Agrees j g h) : Agrees i fn h :=
  fun k hk => (right k (hk.trans_le le)).trans (left k hk)

theorem pairLoop_extend (m : Bool) (r : Edge) (pat : Pattern) (ps : List PairInput)
    (steps : ∀ p ∈ ps, StepExtends m r pat p) (st : PortState) (fn : Assign)
    (sound : st.Sound m r pat fn) :
    let out := pairLoop m st ps
    ∃ g : Assign, Agrees st.next fn g ∧ out.state.Sound m r pat g ∧
      out.cnf.eval g = true ∧ st.next ≤ out.state.next ∧ ClausesBelow out.state.next out.cnf := by
  induction ps generalizing st fn with
  | nil => exact ⟨fn, fun _ _ => rfl, sound, rfl, le_rfl, ClausesBelow.nil⟩
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp steps
    obtain ⟨u, hu, ready, sat, le, low⟩ := head st fn sound
    obtain ⟨g, hg, done, rest, le', low'⟩ := ih tail _ _ ready
    rw [pairLoop]
    exact ⟨g, chain hu le hg, done, (append_iff ..).mpr
      ⟨(low.congr hg).trans sat, rest⟩, le.trans le', (low.mono le').append low'⟩

/-- Initialize the cache with the K1 stars and then consume every
K2 query of this cut, retaining the complete local cache. -/
theorem runCut_extend (m : Bool) (r : Edge) (pat : Pattern)
    (stars : ∀ (ids : Label × Label → Nat) (g : Assign), Agrees 1939 (primaryAssign pat) g →
      (∀ p q, starUse m r p q → Valid r p → Valid r q → p ≠ q →
        (prec m r p q (ids (key p q))).2.eval g = true) →
      ∀ z, (k1 m r z ids).eval g = true)
    (steps : ∀ p ∈ jobs r, StepExtends m r pat p)
    (first : Nat) (base : 1939 ≤ first) (fn : Assign) (keep : Agrees 1939 (primaryAssign pat) fn) :
    let out := runCut m r first
    ∃ g : Assign, Agrees first fn g ∧ out.state.Sound m r pat g ∧
      out.cnf.eval g = true ∧ first ≤ out.state.next ∧ ClausesBelow out.state.next out.cnf := by
  obtain ⟨u, hu, sound, head⟩ := initial_extend base keep stars
  obtain ⟨g, hg, done, rest, le, low⟩ := pairLoop_extend m r pat (jobs r) steps _ _ sound
  have start := initial_le m r first
  have bound := starCut_below m r base
  exact ⟨g, chain hu start hg, done, (append_iff ..).mpr
    ⟨(bound.congr hg).trans head, rest⟩, start.trans le, (bound.mono le).append low⟩

/-- A new cut uses the same primary assignment, a new comparison cache
and the first free variable left by its predecessor. -/
theorem runFamily_extend (m : Bool) (pat : Pattern) (cuts : List Edge)
    (stars : ∀ r (ids : Label × Label → Nat) (g : Assign), Agrees 1939 (primaryAssign pat) g →
      (∀ p q, starUse m r p q → Valid r p → Valid r q → p ≠ q →
        (prec m r p q (ids (key p q))).2.eval g = true) →
      ∀ z, (k1 m r z ids).eval g = true)
    (steps : ∀ r, ∀ p ∈ jobs r, StepExtends m r pat p)
    (first : Nat) (base : 1939 ≤ first) (fn : Assign) (keep : Agrees 1939 (primaryAssign pat) fn) :
    let out := runFamily m cuts first
    ∃ g : Assign, Agrees first fn g ∧ out.cnf.eval g = true ∧
      first ≤ out.next ∧ ClausesBelow out.next out.cnf := by
  induction cuts generalizing first fn with
  | nil => exact ⟨fn, fun _ _ => rfl, rfl, le_rfl, ClausesBelow.nil⟩
  | cons r rs ih =>
    obtain ⟨u, hu, sound, sat, le, low⟩ :=
      runCut_extend m r pat (stars r) (steps r) first base fn keep
    obtain ⟨g, hg, rest, le', low'⟩ := ih _ sound.base _ sound.keep
    rw [runFamily]
    exact ⟨g, chain hu le hg, (append_iff ..).mpr
      ⟨(low.congr hg).trans sat, rest⟩, le.trans le', (low.mono le').append low'⟩

end Db666.KCompare
