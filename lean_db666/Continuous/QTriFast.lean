import TGraphs
import LPrimary

/-! Use the checked primary variable table inside each triangle term. -/

namespace Db666.ThetaT.LBatch.Q

open Theta2610Encoder

private def quickTerm (e : Edge) (stop : Option Edge) (s : Side) : TriTerm :=
  match s with
  | .spoke j r tail =>
    let l := if tail then quickOrder j e r else quickOrder j r e
    match stop with
    | none => .lit l
    | some f => .and2 l (quickOrder e j f)
  | .base r a b =>
    let x := quickOrder r a e
    let y := quickOrder r b e
    match stop with
    | none => .xor2 x y
    | some f => .xorAnd x y (quickOrder e r f)

private theorem quickTerm_eq : quickTerm = term := by
  funext e stop s
  cases s <;> cases stop <;> simp only [quickTerm, term, quickOrder_eq]

private def allowed (t : Shape) : List Edge :=
  (List.finRange 18).filter fun e => decide (e ≠ t.a ∧ e ≠ t.b ∧ e ≠ t.r)

private def stops (t : Shape) (e : Edge) : List (Option Edge) :=
  (if (theta2610Endpoints e).2 = t.u then [] else [(none : Option Edge)]) ++
    (allowed t |>.filter fun f : Edge => theta2610SimpleGraph.mustCross e f).map some

private def quickGraph (t : Shape) : TriGraph :=
  let ns := t.nodes
  (allowed t).flatMap fun e =>
    let ref := ns.idxOf (t.src e)
    let sides := t.used e
    (stops t e).map fun stop =>
      ⟨ref, ns.idxOf (dst e stop), sides.map (quickTerm e stop)⟩

def quickGraphs : List TriGraph := shapes.map quickGraph

theorem quickGraphs_eq : quickGraphs = graphs := by
  have eq : quickGraph = Shape.graph := by
    funext t
    unfold quickGraph
    rw [quickTerm_eq]
    rfl
  rw [quickGraphs, eq]
  rfl

end Db666.ThetaT.LBatch.Q
