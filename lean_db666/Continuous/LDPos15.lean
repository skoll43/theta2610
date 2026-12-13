import LDPosDefs

/-! D2 cut 15. Kernel check of 0 selected clauses in rows 301896–305629. -/

namespace Db666.ThetaT.LBatch

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def dRows15 : ClauseDB :=
  []

theorem dOk15 : dCheck 15 59474 60166 301895 305629 dRows15 = true := by
  decide +kernel

end Db666.ThetaT.LBatch
