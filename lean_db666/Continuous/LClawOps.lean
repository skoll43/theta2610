import K13Extend

/-!
# Indexed lookups in the three-spoke program

A source identifies one pair or leg in the generator. Both chord
indices and the index within a leg list are zero-based. Each lookup
uses only the corresponding short list of operations and checks the
selection conditions used by the full program.
-/

namespace Db666.ThetaT.LBatch

open K13 Theta2610Encoder

inductive Source where
  | pair (p : Bool) (i j : Nat)
  | leg (p : Bool) (i : Nat) (z : K13.Vertex) (g : Theta2610Encoder.Edge) (k : Nat)
  deriving DecidableEq, Repr

private def equationOf : Op → Option Equation
  | .check q => some q
  | _ => none

def Source.read : Source → Option Equation
  | .pair p i j => do
    let c ← (chords p)[i]?
    let d ← (chords p)[j]?
    if c.f < d.f then (pairOps p c d).findSome? equationOf else none
  | .leg p i z g k => do
    let c ← (chords p)[i]?
    if (vertices p).contains z && (D2ThetaRotation.incident z).contains g then
      let l ← (legs p z g)[k]?
      (legOps p c z l).findSome? equationOf
    else none

private theorem check_mem {ops : List Op} {q : Equation}
    (ok : ops.findSome? equationOf = some q) : Op.check q ∈ ops := by
  obtain ⟨xs,op,ys,rfl,hit,_⟩ := List.findSome?_eq_some_iff.mp ok
  have eq : op = Op.check q := by
    cases op <;> simp [equationOf] at hit
    exact congrArg Op.check hit
  exact List.mem_append_right _ (eq ▸ List.mem_cons_self)

theorem Source.mem_program {u : Source} {q : Equation} (ok : u.read = some q) :
    ∃ p, Op.check q ∈ program p := by
  cases u with
  | pair p i j =>
    simp only [Source.read, Bind.bind, Option.bind_eq_some_iff] at ok
    obtain ⟨c,hc,d,hd,found⟩ := ok
    split at found
    · rename_i lt
      refine ⟨p, List.mem_append_left _ (List.mem_append_right _ ?_)⟩
      refine List.mem_flatMap.mpr ⟨c,List.mem_of_getElem? hc,
        List.mem_flatMap.mpr ⟨d,List.mem_of_getElem? hd,?_⟩⟩
      rw [ite_eq_left lt]
      exact check_mem found
    · contradiction
  | leg p i z g k =>
    simp only [Source.read, Bind.bind, Option.bind_eq_some_iff] at ok
    obtain ⟨c,hc,found⟩ := ok
    split at found
    · rename_i allowed
      obtain ⟨hz,hg⟩ := (Bool.and_eq_true ..).mp allowed
      obtain ⟨l,hl,hit⟩ := Option.bind_eq_some_iff.mp found
      refine ⟨p, List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,List.mem_of_getElem? hc,
        List.mem_flatMap.mpr ⟨z,List.contains_iff_mem.mp hz,?_⟩⟩)⟩
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g,List.contains_iff_mem.mp hg,
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,List.mem_of_getElem? hl,check_mem hit⟩)⟩)
    · contradiction

theorem Source.holds {a : Assign} {s : K13.Sides} (h : K13.Both a s)
    {u : Source} {q : K13.Equation} (ok : u.read = some q) : q.Holds a s := by
  obtain ⟨p,mem⟩ := Source.mem_program ok
  exact laws (h p).1 (h p).2 _ mem

end Db666.ThetaT.LBatch
