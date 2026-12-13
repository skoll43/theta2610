import LDPosDefs

/-! D2 cut 13. Kernel check of 4 selected clauses in rows 294420–298161. -/

namespace Db666.ThetaT.LBatch

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def dRows13 : ClauseDB :=
  [(294421, [negLit 188, posLit 6, posLit 58088]),
   (294425, [negLit 188, posLit 7, posLit 58089]),
   (294745, [posLit 97, negLit 58089, posLit 58155]),
   (294752, [negLit 58088, negLit 58155])]

theorem dOk13 : dCheck 13 58088 58782 294419 298161 dRows13 = true := by
  decide +kernel

end Db666.ThetaT.LBatch
