import LKPosQuick

/-! K cut 14. Check both cursors and 0 selected clauses in rows 196057–210001. -/

namespace Db666.ThetaT.LBatch.KPos

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

def rows14 : ClauseDB :=
  []

theorem ok14 : checkCut 14 38834 41697 196056 210001 rows14 = true := by
  rw [← Quick.fast_eq]
  decide +kernel

end Db666.ThetaT.LBatch.KPos
