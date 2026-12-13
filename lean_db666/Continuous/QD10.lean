import QDQuick

/-! D2 cut 10. Kernel check of 52 selected clauses in rows 283542–287283. -/

namespace Db666.ThetaT.LBatch.Q

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def dRows10 : ClauseDB :=
  [(283544, [posLit 158, negLit 3, posLit 56080]),
   (283549, [posLit 158, posLit 4, negLit 56081]),
   (283551, [negLit 260, posLit 18, posLit 56082]),
   (283553, [posLit 260, posLit 18, negLit 56082]),
   (283555, [negLit 260, posLit 19, posLit 56083]),
   (283557, [posLit 260, posLit 19, negLit 56083]),
   (283632, [posLit 1698, posLit 75, posLit 56102]),
   (283642, [negLit 1803, posLit 86, negLit 56105]),
   (283647, [negLit 1894, negLit 77, posLit 56106]),
   (283649, [posLit 1894, negLit 77, negLit 56106]),
   (283651, [negLit 1894, negLit 87, posLit 56107]),
   (283653, [posLit 1894, negLit 87, negLit 56107]),
   (283744, [negLit 56080, posLit 67, negLit 619, posLit 56123]),
   (283748, [negLit 159, negLit 169, negLit 56124]),
   (283752, [negLit 56125, posLit 56124]),
   (283761, [posLit 56125, negLit 56123, posLit 56081]),
   (284041, [negLit 56080, negLit 56104, posLit 628, negLit 56178]),
   (284046, [posLit 56105, posLit 56081, posLit 733, posLit 56179]),
   (284057, [negLit 1747, negLit 1748, negLit 56181]),
   (284059, [negLit 56182, posLit 56181]),
   (284072, [posLit 56182, posLit 56178, negLit 56179]),
   (284187, [negLit 55, posLit 56083, negLit 56206]),
   (284192, [posLit 249, posLit 250, negLit 56207]),
   (284196, [negLit 56208, posLit 56207]),
   (284202, [posLit 260, posLit 17, negLit 56209]),
   (284203, [negLit 56208, posLit 56209, posLit 56082]),
   (284205, [posLit 56208, posLit 56082, posLit 56206]),
   (284209, [negLit 56082, negLit 67, negLit 56210]),
   (284216, [posLit 56210, negLit 56083]),
   (285372, [negLit 56426, posLit 550]),
   (285373, [negLit 56426, posLit 862]),
   (285374, [posLit 56426, negLit 550, negLit 862]),
   (285375, [negLit 56426, posLit 56, posLit 67]),
   (285377, [posLit 56426, posLit 67, posLit 55]),
   (285378, [posLit 56426, negLit 67, negLit 55]),
   (285379, [negLit 56426, negLit 56, negLit 67]),
   (285590, [posLit 56107, posLit 55, posLit 780, posLit 56463]),
   (285603, [posLit 1894, negLit 66, posLit 56466]),
   (285608, [posLit 56465, posLit 56106, negLit 56463]),
   (285609, [negLit 56465, negLit 56466, posLit 56106]),
   (285818, [posLit 67, posLit 56106, negLit 56503]),
   (285819, [negLit 67, negLit 56106, posLit 56503]),
   (285824, [negLit 56503, negLit 56107]),
   (285825, [posLit 56503, posLit 56107]),
   (287222, [negLit 56102, negLit 56104, posLit 718, negLit 56763]),
   (287225, [posLit 56105, negLit 56103, posLit 56764]),
   (287227, [posLit 56105, posLit 56103, posLit 823, posLit 56764]),
   (287232, [posLit 56763, negLit 56764]),
   (287271, [posLit 56104, negLit 56106, posLit 56772]),
   (287272, [negLit 56104, negLit 56106, negLit 720, posLit 56772]),
   (287279, [posLit 56107, posLit 56105, negLit 825, negLit 56773]),
   (287282, [negLit 56772, posLit 56773])]

theorem dOk10 : DQuick.fast 10 56080 56774 283541 287283 dRows10 = true := by
  decide +kernel

end Db666.ThetaT.LBatch.Q
