import QDQuick

/-! D2 cut 0. Kernel check of 57 selected clauses in rows 249456–252731. -/

namespace Db666.ThetaT.LBatch.Q

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def dRows00 : ClauseDB :=
  [(249456, [negLit 512, negLit 2, negLit 49771]),
   (249457, [negLit 512, posLit 2, posLit 49771]),
   (249460, [negLit 512, posLit 29, negLit 49772]),
   (249461, [negLit 512, negLit 29, posLit 49772]),
   (249467, [posLit 617, posLit 3, negLit 49773]),
   (249470, [posLit 617, posLit 30, posLit 49774]),
   (249482, [posLit 826, negLit 5, posLit 49777]),
   (249484, [negLit 826, posLit 32, negLit 49778]),
   (249544, [negLit 1744, negLit 13, negLit 49793]),
   (249546, [posLit 1744, negLit 13, posLit 49793]),
   (249548, [negLit 1744, posLit 40, negLit 49794]),
   (249549, [negLit 1744, negLit 40, posLit 49794]),
   (249550, [posLit 1744, posLit 40, posLit 49794]),
   (249552, [negLit 1848, negLit 14, negLit 49795]),
   (249554, [posLit 1848, negLit 14, posLit 49795]),
   (249556, [negLit 1848, posLit 41, negLit 49796]),
   (249559, [posLit 1848, negLit 41, negLit 49796]),
   (249562, [posLit 49797, posLit 224, posLit 406]),
   (249564, [negLit 49797, negLit 16, negLit 15]),
   (249565, [posLit 49797, negLit 1, negLit 15]),
   (249567, [negLit 49797, posLit 16, posLit 1]),
   (249639, [negLit 49778, negLit 15, negLit 49810]),
   (249641, [posLit 49778, negLit 15, negLit 318, negLit 49810]),
   (249644, [negLit 49777, posLit 49810]),
   (249808, [negLit 49794, negLit 15, negLit 49839]),
   (249813, [negLit 1743, posLit 1757, negLit 49840]),
   (249818, [negLit 49841, posLit 49840]),
   (249826, [posLit 49841, negLit 49793, posLit 49839]),
   (249839, [posLit 1, negLit 49771, posLit 49844]),
   (249844, [negLit 49844, negLit 49772]),
   (250076, [negLit 1, posLit 49793, negLit 49885]),
   (250082, [negLit 1745, negLit 1770, negLit 49886]),
   (250086, [negLit 49887, negLit 418]),
   (250087, [negLit 49887, posLit 49886]),
   (250090, [negLit 1744, posLit 53, posLit 49888]),
   (250096, [posLit 49887, posLit 49885, posLit 49794]),
   (250098, [negLit 49887, negLit 49888, posLit 49794]),
   (250122, [negLit 49771, posLit 49773, negLit 49893]),
   (250132, [negLit 49774, negLit 49772, negLit 328, posLit 49894]),
   (250135, [posLit 49893, negLit 49894]),
   (250177, [posLit 49771, posLit 49777, negLit 148, posLit 49902]),
   (250182, [posLit 49778, posLit 49772, negLit 330, negLit 49903]),
   (250189, [negLit 828, negLit 840, negLit 49905]),
   (250194, [negLit 49906, posLit 49905]),
   (250206, [posLit 49906, negLit 49902, posLit 49903]),
   (250507, [posLit 49771, negLit 49795, posLit 49965]),
   (250508, [negLit 49771, negLit 49795, posLit 157, posLit 49965]),
   (250515, [posLit 49796, posLit 49772, negLit 339, negLit 49966]),
   (250518, [negLit 524, negLit 549, negLit 49967]),
   (250526, [negLit 49969, posLit 49967]),
   (250530, [negLit 512, posLit 1848, posLit 49970]),
   (250535, [negLit 49970, negLit 66, posLit 49971]),
   (250537, [negLit 49969, negLit 49971, negLit 49965]),
   (250539, [posLit 49969, negLit 49965, posLit 49966]),
   (252723, [posLit 49793, posLit 49795, posLit 223, negLit 50377]),
   (252724, [posLit 49796, negLit 49794, posLit 50378]),
   (252731, [posLit 50377, negLit 50378])]

theorem dOk00 : DQuick.fast 0 49771 50379 249455 252731 dRows00 = true := by
  decide +kernel

end Db666.ThetaT.LBatch.Q
