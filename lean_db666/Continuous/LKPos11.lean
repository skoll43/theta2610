import LKPosQuick

/-! K cut 11. Check both cursors and 0 selected clauses in rows 154270–168190. -/

namespace Db666.ThetaT.LBatch.KPos

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

def rows11 : ClauseDB :=
  []

theorem ok11 : checkCut 11 30257 33114 154269 168190 rows11 = true := by
  rw [← Quick.fast_eq]
  decide +kernel

end Db666.ThetaT.LBatch.KPos
