import LDPosDefs

/-! D2 cut 17. Kernel check of 0 selected clauses in rows 309364–313097. -/

namespace Db666.ThetaT.LBatch

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def dRows17 : ClauseDB :=
  []

theorem dOk17 : dCheck 17 60858 61550 309363 313097 dRows17 = true := by
  decide +kernel

end Db666.ThetaT.LBatch
