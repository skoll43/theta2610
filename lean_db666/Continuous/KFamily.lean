import KPairSyntax

/-!
# Running K on one or more directed cuts

The comparison cache is local to a cut. Its variable cursor passes
from the last K2 equation of each cut to the K1 stars of the next.
-/

namespace Db666.KCompare

open Theta2610Encoder

structure PairRun where
  state : PortState
  rows : List PairOutput
  cnf : CNF

def pairLoop (mirror : Bool) : PortState → List PairInput → PairRun
  | st, [] => ⟨st, [], []⟩
  | st, p :: ps =>
    let a := st.step mirror p
    let b := pairLoop mirror a.state ps
    ⟨b.state, a :: b.rows, a.cnf ++ b.cnf⟩


def runCut (mirror : Bool) (r : Edge) (first : Nat) : PairRun :=
  let pairs := pairLoop mirror (PortState.initial mirror r first) (jobs r)
  {pairs with cnf := starCut mirror r (starIdFrom mirror r first) ++ pairs.cnf}

structure FamilyOutput where
  next : Nat
  cuts : List PairRun
  cnf : CNF

def runFamily (mirror : Bool) : List Edge → Nat → FamilyOutput
  | [], first => ⟨first, [], []⟩
  | r :: rs, first =>
    let a := runCut mirror r first
    let b := runFamily mirror rs a.state.next
    ⟨b.next, a :: b.cuts, a.cnf ++ b.cnf⟩

def family (mirror : Bool) : FamilyOutput := runFamily mirror (List.finRange 18) 1939

def familyCNF (mirror : Bool) : CNF := (family mirror).cnf

end Db666.KCompare
