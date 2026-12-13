import LKPosQuick

/-! K cut 13. Check both cursors and 0 selected clauses in rows 182120–196056. -/

namespace Db666.ThetaT.LBatch.KPos

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

def rows13 : ClauseDB :=
  []

theorem ok13 : checkCut 13 35973 38834 182119 196056 rows13 = true := by
  rw [← Quick.fast_eq]
  decide +kernel

end Db666.ThetaT.LBatch.KPos
