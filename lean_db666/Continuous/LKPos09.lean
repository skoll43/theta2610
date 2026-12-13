import LKPosQuick

/-! K cut 9. Check both cursors and 18 selected clauses in rows 126665–140330. -/

namespace Db666.ThetaT.LBatch.KPos

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

def rows09 : ClauseDB :=
  [(126666, [posLit 6, negLit 33, negLit 24616]),
   (126670, [posLit 6, posLit 33, negLit 1009, negLit 24616]),
   (126671, [posLit 24616]),
   (126794, [posLit 6, negLit 111, negLit 24642]),
   (126798, [posLit 6, posLit 111, negLit 1021, negLit 24642]),
   (126975, [negLit 24683, negLit 195]),
   (126976, [negLit 24683, negLit 1854]),
   (126981, [posLit 24683, posLit 279, negLit 20, posLit 24685]),
   (126984, [negLit 24683, negLit 14, posLit 279, negLit 20, posLit 24686]),
   (126987, [posLit 1911, negLit 104, posLit 24689]),
   (126988, [negLit 1911, posLit 24690]),
   (126994, [negLit 24685, negLit 24689]),
   (126996, [negLit 24685, negLit 24690, posLit 24642]),
   (127000, [negLit 24686, negLit 24689, posLit 24642]),
   (127283, [posLit 6, negLit 21, negLit 24744]),
   (127286, [posLit 6, posLit 21, posLit 1008, posLit 24744]),
   (127306, [negLit 279, negLit 20, posLit 24744]),
   (127308, [posLit 279, posLit 6, negLit 24744])]

theorem ok09 : checkCut 9 24616 27398 126664 140330 rows09 = true := by
  rw [← Quick.fast_eq]
  decide +kernel

end Db666.ThetaT.LBatch.KPos
