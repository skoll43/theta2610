import LDPosDefs

/-! D2 cut 18. Kernel check of 0 selected clauses in rows 313098–316831. -/

namespace Db666.ThetaT.LBatch

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def dRows18 : ClauseDB :=
  []

theorem dOk18 : dCheck 18 61550 62242 313097 316831 dRows18 = true := by
  decide +kernel

end Db666.ThetaT.LBatch
