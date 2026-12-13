import LDPosDefs

/-! D2 cut 14. Kernel check of 0 selected clauses in rows 298162–301895. -/

namespace Db666.ThetaT.LBatch

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def dRows14 : ClauseDB :=
  []

theorem dOk14 : dCheck 14 58782 59474 298161 301895 dRows14 = true := by
  decide +kernel

end Db666.ThetaT.LBatch
