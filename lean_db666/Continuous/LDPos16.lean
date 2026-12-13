import LDPosDefs

/-! D2 cut 16. Kernel check of 0 selected clauses in rows 305630–309363. -/

namespace Db666.ThetaT.LBatch

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def dRows16 : ClauseDB :=
  []

theorem dOk16 : dCheck 16 60166 60858 305629 309363 dRows16 = true := by
  decide +kernel

end Db666.ThetaT.LBatch
