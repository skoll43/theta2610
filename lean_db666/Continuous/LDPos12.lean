import LDPosDefs

/-! D2 cut 12. Kernel check of 9 selected clauses in rows 290852–294419. -/

namespace Db666.ThetaT.LBatch

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def dRows12 : ClauseDB :=
  [(290854, [posLit 279, negLit 20, posLit 57431]),
   (290858, [posLit 279, negLit 21, posLit 57432]),
   (290949, [negLit 1911, negLit 104, posLit 57455]),
   (290952, [negLit 1911, posLit 111, negLit 57456]),
   (291092, [posLit 57479, negLit 97, posLit 6]),
   (291094, [negLit 57479, posLit 7, posLit 6]),
   (291689, [negLit 57431, negLit 57455, posLit 929, negLit 57588]),
   (291692, [posLit 57456, negLit 57432, posLit 57589]),
   (291699, [posLit 57588, negLit 57589])]

theorem dOk12 : dCheck 12 57431 58088 290851 294419 dRows12 = true := by
  decide +kernel

end Db666.ThetaT.LBatch
