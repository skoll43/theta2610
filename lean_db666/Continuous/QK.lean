import QK00
import QK01
import QK02
import QK03
import QK04
import QK05
import QK06
import QK07
import QK08
import QK09
import QK10
import QK11
import QK12
import QK13
import QK14
import QK15
import QK16
import QK17

/-! The selected K clauses occur at their exact global positions. -/

namespace Db666.ThetaT.LBatch.Q

open KCompare

def kRows : ClauseDB :=
  K.rows00 ++
    (K.rows01 ++
    (K.rows02 ++
    (K.rows03 ++
    (K.rows04 ++
    (K.rows05 ++
    (K.rows06 ++
    (K.rows07 ++
    (K.rows08 ++
    (K.rows09 ++
    (K.rows10 ++
    (K.rows11 ++
    (K.rows12 ++
    (K.rows13 ++
    (K.rows14 ++
    (K.rows15 ++
    (K.rows16 ++
    (K.rows17 ++
    ([]))))))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem kPos : Span (family false).cnf 15288 249455 kRows := by
  have h : K.Chain (List.finRange 18) 1939 49771 15288 249455 kRows := by
    have chain := K.advance K.ok00
      (K.advance K.ok01
      (K.advance K.ok02
      (K.advance K.ok03
      (K.advance K.ok04
      (K.advance K.ok05
      (K.advance K.ok06
      (K.advance K.ok07
      (K.advance K.ok08
      (K.advance K.ok09
      (K.advance K.ok10
      (K.advance K.ok11
      (K.advance K.ok12
      (K.advance K.ok13
      (K.advance K.ok14
      (K.advance K.ok15
      (K.advance K.ok16
      (K.advance K.ok17
      (K.done 49771 249455))))))))))))))))))
    exact chain
  exact h.1

end Db666.ThetaT.LBatch.Q
