import LKPosQuick

/-! K cut 12. Check both cursors and 0 selected clauses in rows 168191–182119. -/

namespace Db666.ThetaT.LBatch.KPos

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

def rows12 : ClauseDB :=
  []

theorem ok12 : checkCut 12 33114 35973 168190 182119 rows12 = true := by
  rw [← Quick.fast_eq]
  decide +kernel

end Db666.ThetaT.LBatch.KPos
