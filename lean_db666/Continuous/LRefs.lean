import LRows
import LBatch

/-! Each local table is a sublist of the same list of numbered clauses. -/

namespace Db666.ThetaT.LBatch

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

private theorem found17 : leaf17.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found18 : leaf18.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found21 : leaf21.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found22 : leaf22.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found36 : leaf36.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found40 : leaf40.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found41 : leaf41.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found48 : leaf48.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found53 : leaf53.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found55 : leaf55.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found58 : leaf58.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found59 : leaf59.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found61 : leaf61.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found64 : leaf64.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found65 : leaf65.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found74 : leaf74.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found75 : leaf75.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found76 : leaf76.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found77 : leaf77.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found79 : leaf79.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found80 : leaf80.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found83 : leaf83.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found102 : leaf102.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found106 : leaf106.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found107 : leaf107.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found108 : leaf108.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found111 : leaf111.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found124 : leaf124.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found125 : leaf125.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found126 : leaf126.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found127 : leaf127.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found130 : leaf130.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found151 : leaf151.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found216 : leaf216.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found225 : leaf225.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found227 : leaf227.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found230 : leaf230.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found248 : leaf248.table.isSublist sourceRows = true := by
  decide +kernel

private theorem found262 : leaf262.table.isSublist sourceRows = true := by
  decide +kernel

theorem references : certificates.all (fun c => c.table.isSublist sourceRows) = true := by
  simp only [certificates, List.all_cons, List.all_nil, Bool.true_and,
    found17, found18, found21, found22, found36, found40, found41,
    found48, found53, found55, found58, found59, found61, found64,
    found65, found74, found75, found76, found77, found79, found80,
    found83, found102, found106, found107, found108, found111, found124,
    found125, found126, found127, found130, found151, found216, found225,
    found227, found230, found248, found262]

end Db666.ThetaT.LBatch
