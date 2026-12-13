import LKPosQuick

/-! K cut 10. Check both cursors and 15 selected clauses in rows 140331–154269. -/

namespace Db666.ThetaT.LBatch.KPos

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

def rows10 : ClauseDB :=
  [(140335, [posLit 7, posLit 97, posLit 1120, posLit 27398]),
   (141117, [posLit 7, posLit 22, posLit 1113, posLit 27567]),
   (141136, [posLit 7, posLit 97, posLit 27571]),
   (141143, [negLit 27398, negLit 27571, posLit 27572]),
   (141146, [negLit 27572, posLit 7, negLit 27573]),
   (141154, [posLit 22, posLit 97, posLit 1133, posLit 27574]),
   (141157, [negLit 27398, negLit 27574, posLit 27575]),
   (141161, [negLit 27575, negLit 27567, posLit 27576]),
   (141164, [negLit 27577, posLit 922]),
   (141170, [posLit 27577, posLit 27573, negLit 27576]),
   (147239, [posLit 7, negLit 22, negLit 1113, posLit 28825]),
   (147757, [negLit 28934, posLit 280]),
   (147761, [posLit 188, posLit 6, posLit 28934, posLit 28936]),
   (147770, [posLit 287, posLit 28941]),
   (147778, [negLit 28936, negLit 28941, negLit 28825])]

theorem ok10 : checkCut 10 27398 30257 140330 154269 rows10 = true := by
  rw [← Quick.fast_eq]
  decide +kernel

end Db666.ThetaT.LBatch.KPos
