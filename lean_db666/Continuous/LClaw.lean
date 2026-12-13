import LClawData

/-!
# The K₁,₃ rows in the local RUP certificates

The same assignment interprets all rows of both poles. A group's
semantic proof uses its clauses and operands. The one-based positions
are retained to compare the resulting rows with the certificate inputs.
-/

namespace Db666.ThetaT.LBatch

open Claw

def clawRows : ClauseDB :=
  rows batch0 ++ (rows batch1 ++ (rows batch2 ++ (rows batch3 ++
  (rows batch4 ++ (rows batch5 ++ (rows batch6 ++ (rows batch7 ++
  (rows batch8 ++ (rows batch9 ++ (rows batch10 ++ (rows batch11 ++
  rows batch12)))))))))))

private theorem combine_rows {a : Assign} {cs ds : ClauseDB}
    (h : dbEval a cs = true) (k : dbEval a ds = true) : dbEval a (cs ++ ds) = true := by
  rw [dbEval, List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,k⟩

theorem claw_sat {a : Assign} {s : K13.Sides} (h : K13.Both a s) (f : Assign)
    (keep : KSignedSum.Agrees 1939 a f) :
    ∃ g, KSignedSum.Agrees 63593 f g ∧ dbEval g clawRows = true := by
  refine ⟨Claw.extend signals a s f, extend_keep signals a s f, ?_⟩
  unfold clawRows
  refine combine_rows (sat h keep ok0) ?_
  refine combine_rows (sat h keep ok1) ?_
  refine combine_rows (sat h keep ok2) ?_
  refine combine_rows (sat h keep ok3) ?_
  refine combine_rows (sat h keep ok4) ?_
  refine combine_rows (sat h keep ok5) ?_
  refine combine_rows (sat h keep ok6) ?_
  refine combine_rows (sat h keep ok7) ?_
  refine combine_rows (sat h keep ok8) ?_
  refine combine_rows (sat h keep ok9) ?_
  refine combine_rows (sat h keep ok10) ?_
  exact combine_rows (sat h keep ok11) (sat h keep ok12)

end Db666.ThetaT.LBatch
