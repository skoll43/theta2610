import WK00
import WK01
import WK02
import WK03
import WK04
import WK05
import WK06
import WK07
import WK08
import WK09
import WK10
import WK11
import WK12
import WK13
import WK14
import WK15
import WK16
import WK17

/-! The selected K clauses occur at their exact global positions. -/

namespace Db666.ThetaT.LBatch.W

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
  have h : Q.K.Chain (List.finRange 18) 1939 49771 15288 249455 kRows := by
    have chain := Q.K.advance K.ok00
      (Q.K.advance K.ok01
      (Q.K.advance K.ok02
      (Q.K.advance K.ok03
      (Q.K.advance K.ok04
      (Q.K.advance K.ok05
      (Q.K.advance K.ok06
      (Q.K.advance K.ok07
      (Q.K.advance K.ok08
      (Q.K.advance K.ok09
      (Q.K.advance K.ok10
      (Q.K.advance K.ok11
      (Q.K.advance K.ok12
      (Q.K.advance K.ok13
      (Q.K.advance K.ok14
      (Q.K.advance K.ok15
      (Q.K.advance K.ok16
      (Q.K.advance K.ok17
      (Q.K.done 49771 249455))))))))))))))))))
    exact chain
  exact h.1

end Db666.ThetaT.LBatch.W
