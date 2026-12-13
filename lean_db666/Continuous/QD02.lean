import QDQuick

/-! D2 cut 2. Kernel check of 23 selected clauses in rows 256008–259275. -/

namespace Db666.ThetaT.LBatch.Q

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def dRows02 : ClauseDB :=
  [(256011, [posLit 228, negLit 15, negLit 50987]),
   (256014, [posLit 228, negLit 20, posLit 50988]),
   (256038, [posLit 750, negLit 78, posLit 50994]),
   (256096, [negLit 1775, negLit 40, negLit 51009]),
   (256101, [negLit 1775, negLit 103, posLit 51010]),
   (256265, [posLit 50987, posLit 33, posLit 319, negLit 51040]),
   (256269, [posLit 229, posLit 279, negLit 51041]),
   (256270, [negLit 51042, posLit 51041]),
   (256280, [posLit 51042, posLit 51040, negLit 50988]),
   (256633, [negLit 51108, negLit 466]),
   (256634, [negLit 51108, negLit 1035]),
   (256639, [posLit 51108, posLit 33, posLit 45]),
   (256640, [negLit 51108, posLit 46, posLit 33]),
   (257862, [negLit 50993, posLit 51009, negLit 51334]),
   (257867, [posLit 50993, posLit 51009, posLit 359, negLit 51334]),
   (257872, [negLit 51010, negLit 50994, negLit 970, posLit 51335]),
   (257878, [negLit 1773, posLit 1813, negLit 51337]),
   (257883, [negLit 51338, posLit 51337]),
   (257896, [posLit 51338, posLit 51334, negLit 51335]),
   (258359, [posLit 33, posLit 51009, negLit 376, posLit 51424]),
   (258361, [negLit 1776, negLit 1827, negLit 51425]),
   (258366, [negLit 51426, posLit 51425]),
   (258374, [posLit 51426, negLit 51424, negLit 51010])]

theorem dOk02 : DQuick.fast 2 50987 51593 256007 259275 dRows02 = true := by
  decide +kernel

end Db666.ThetaT.LBatch.Q
