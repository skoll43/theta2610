import QKBase

/-! K cut 14. Check 58 requested clauses in rows 196057–210001. -/

namespace Db666.ThetaT.LBatch.Q.K

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

def rows14 : ClauseDB :=
  [(196083, [negLit 26, negLit 94, posLit 1552, posLit 38837]),
   (196085, [posLit 94, posLit 131, posLit 38838]),
   (196086, [negLit 94, negLit 131, negLit 38838]),
   (196092, [negLit 26, negLit 131, negLit 38839]),
   (196095, [negLit 26, posLit 131, posLit 1559, posLit 38839]),
   (196100, [negLit 38837, posLit 38838, posLit 38839]),
   (202366, [negLit 26, posLit 123, negLit 40143]),
   (202441, [posLit 123, posLit 131, posLit 40158]),
   (202448, [negLit 38839, negLit 40158, posLit 40159]),
   (202451, [negLit 40159, posLit 40143, negLit 40160]),
   (202455, [negLit 40161, negLit 306]),
   (202458, [negLit 40162, negLit 1934]),
   (202465, [posLit 40161, negLit 309, posLit 40165]),
   (202475, [posLit 40162, posLit 1936, negLit 129, posLit 40171]),
   (202499, [negLit 40165, negLit 40171, posLit 40160]),
   (202595, [posLit 94, negLit 130, posLit 40189]),
   (202690, [negLit 130, posLit 131, negLit 1637, negLit 40207]),
   (202739, [negLit 38838, posLit 131, posLit 40219]),
   (202743, [negLit 40219, posLit 94, posLit 40220]),
   (202746, [negLit 38838, posLit 40207, negLit 40221]),
   (202753, [posLit 40221, negLit 40189, negLit 40222]),
   (202756, [posLit 40223, negLit 915, negLit 1826]),
   (202760, [posLit 914, negLit 40223, posLit 96, posLit 40225]),
   (202768, [negLit 1938, negLit 132, posLit 40231]),
   (202776, [negLit 40225, negLit 40231, negLit 40220, posLit 40222]),
   (202912, [negLit 11, negLit 26, negLit 40253]),
   (203842, [posLit 40447, posLit 210, posLit 1333]),
   (203845, [posLit 40448, negLit 306, posLit 1346]),
   (203853, [negLit 40447, negLit 9, negLit 214, posLit 40452]),
   (203857, [negLit 40448, posLit 24, negLit 309, negLit 25, posLit 40456]),
   (203892, [negLit 40452, negLit 40456, posLit 40253]),
   (203904, [posLit 40253, negLit 26, posLit 40459]),
   (203906, [negLit 40459, negLit 11, negLit 40460]),
   (203913, [negLit 26, posLit 130, posLit 1558, negLit 40461]),
   (203917, [negLit 11, posLit 130, negLit 40462]),
   (203925, [posLit 40253, posLit 40461, negLit 40463]),
   (203928, [posLit 40463, posLit 40462, posLit 40464]),
   (203932, [posLit 40465, negLit 219, negLit 1756]),
   (203934, [negLit 40466, posLit 1769]),
   (203941, [posLit 218, negLit 40465, negLit 13, posLit 40470]),
   (203946, [posLit 312, posLit 27, posLit 40466, posLit 40473]),
   (203980, [negLit 40470, negLit 40473, posLit 40460, negLit 40464]),
   (209309, [negLit 114, negLit 119, negLit 41560]),
   (209377, [negLit 41573, negLit 1204]),
   (209378, [negLit 41573, negLit 1418]),
   (209384, [posLit 41573, negLit 1208, posLit 41576]),
   (209391, [negLit 1313, negLit 118, posLit 41581]),
   (209406, [negLit 41576, negLit 41581, posLit 41560]),
   (209621, [negLit 119, posLit 123, negLit 41623]),
   (209627, [negLit 41622, posLit 123, posLit 41624]),
   (209630, [negLit 41624, posLit 41623, negLit 41625]),
   (209638, [posLit 1313, negLit 118, posLit 41625]),
   (209639, [posLit 1313, negLit 118, posLit 41622]),
   (209844, [negLit 41667, posLit 1423]),
   (209845, [negLit 41667, posLit 1846]),
   (209854, [negLit 1422, negLit 124, posLit 41667, posLit 41671]),
   (209858, [posLit 127, negLit 1847, negLit 128, posLit 41675]),
   (209889, [negLit 41671, negLit 41675, negLit 123])]

theorem ok14 : Block 14 38834 41697 196056 210001 rows14 :=
  checked (show KPos.checkCut 14 38834 41697 196056 210001 rows14 = true by
    rw [← KPos.Quick.fast_eq]
    decide +kernel)

end Db666.ThetaT.LBatch.Q.K
