import C26ClawData

/-! A single extension satisfies the selected clauses from both poles. -/

namespace Db666.ThetaT.LBatch.C26

open Claw ClawTable

private def batches : List (List Group) := [batch0, batch1, batch2, batch3, batch4, batch5, batch6, batch7, batch8, batch9, batch10, batch11, batch12, batch13, batch14, batch15, batch16, batch17, batch18, batch19, batch20]

def clawRows : ClauseDB := batches.flatMap Claw.rows

private theorem checked : batches.all (valid signals) = true := by
  simp only [batches, List.all_cons, List.all_nil, Bool.true_and, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19, ok20]

theorem claw_sat {a : Assign} {s : K13.Sides} (h : K13.Both a s) (f : Assign)
    (keep : KSignedSum.Agrees 1939 a f) :
    ∃ g, KSignedSum.Agrees 63593 f g ∧ dbEval g clawRows = true := by
  refine ⟨Claw.extend signals a s f, extend_keep signals a s f, List.all_eq_true.mpr ?_⟩
  intro row mem
  obtain ⟨batch, hb, hr⟩ := List.mem_flatMap.mp mem
  exact List.all_eq_true.mp (Claw.sat h keep (List.all_eq_true.mp checked batch hb)) row hr

end Db666.ThetaT.LBatch.C26
