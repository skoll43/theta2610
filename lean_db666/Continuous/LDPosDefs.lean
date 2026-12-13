import D2PairFamily
import LSpan

/-!
# Numbered clauses in a single D2 cut

Use the cut at its original position in the Lean enumeration. A successful
check verifies both cursors and every requested clause, including its sign
and its position in the emitted sequence.
-/

namespace Db666.ThetaT.LBatch

open D2Geometry

def dCut (k : Fin 21) : PairFamily.ThetaCut :=
  (PairFamily.archivedCuts false)[k.val]'(by rw [PairFamily.archivedCuts_length]; exact k.isLt)

def dCheck (k : Fin 21) (first next start stop : Nat) (rows : ClauseDB) : Bool :=
  let r := PairCut.run false (dCut k) first
  r.state.next == next && r.cnf.length + start == stop && fits r.cnf (start + 1) rows

end Db666.ThetaT.LBatch
