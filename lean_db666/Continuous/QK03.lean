import QKBase

/-! K cut 3. Check 73 requested clauses in rows 48776–62441. -/

namespace Db666.ThetaT.LBatch.Q.K

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

def rows03 : ClauseDB :=
  [(48776, [negLit 1, negLit 45, posLit 8718]),
   (48778, [negLit 1, posLit 45, negLit 410, posLit 8718]),
   (48782, [negLit 8718]),
   (48783, [posLit 16, posLit 44, posLit 8719]),
   (48785, [posLit 16, negLit 44, negLit 422, posLit 8719]),
   (48789, [negLit 44, posLit 54, posLit 8720]),
   (48793, [posLit 44, posLit 54, posLit 465, posLit 8720]),
   (48795, [posLit 16, posLit 54, posLit 8721]),
   (48803, [negLit 8719, negLit 8720, negLit 8721]),
   (48806, [posLit 1, posLit 16, negLit 8722]),
   (48808, [negLit 1, posLit 16, posLit 406, negLit 8722]),
   (48812, [posLit 1, negLit 44, negLit 8723]),
   (48817, [negLit 8724, negLit 136]),
   (48818, [negLit 8724, negLit 827]),
   (48824, [posLit 8724, negLit 224, posLit 8727]),
   (48829, [posLit 839, negLit 32, posLit 8730]),
   (48831, [posLit 839, posLit 32, posLit 8732]),
   (48842, [negLit 8727, negLit 8730, posLit 8723]),
   (48845, [negLit 8727, negLit 8732, posLit 8722]),
   (48856, [negLit 1, posLit 54, posLit 8733]),
   (48857, [posLit 1, negLit 54, negLit 8733]),
   (48861, [posLit 1, posLit 54, negLit 419, negLit 8733]),
   (48862, [negLit 8734, negLit 145]),
   (48863, [negLit 8734, negLit 1849]),
   (48864, [posLit 8734, posLit 145, posLit 1849]),
   (48868, [posLit 8734, posLit 224, negLit 15, posLit 8736]),
   (48869, [posLit 8734, negLit 224, posLit 8737]),
   (48871, [negLit 8734, negLit 14, posLit 224, negLit 15, posLit 8737]),
   (48874, [posLit 1861, negLit 41, posLit 8740]),
   (48875, [negLit 1861, posLit 8741]),
   (48883, [negLit 8736, negLit 8741, posLit 8733]),
   (48887, [negLit 8737, negLit 8740, posLit 8733]),
   (48889, [negLit 8737, negLit 8741, posLit 8722, negLit 8733]),
   (49374, [posLit 1, negLit 16, negLit 8842]),
   (49380, [negLit 224, negLit 15, posLit 8842]),
   (49385, [posLit 1, negLit 45, posLit 8843]),
   (49394, [posLit 8718, negLit 8843, negLit 8844]),
   (49397, [posLit 8844, posLit 1, posLit 8845]),
   (49415, [posLit 8849, negLit 917, posLit 240]),
   (49416, [negLit 8849, negLit 20, negLit 8845]),
   (54732, [posLit 44, negLit 52, negLit 9921]),
   (54739, [posLit 16, negLit 52, negLit 430, posLit 9922]),
   (54744, [negLit 8719, posLit 9921, posLit 9923]),
   (54748, [negLit 9923, negLit 9922, posLit 9924]),
   (54773, [posLit 9929, negLit 247, posLit 1653]),
   (54775, [negLit 9930, posLit 1758]),
   (54777, [negLit 9931, posLit 860]),
   (54780, [negLit 9932, posLit 861]),
   (54781, [negLit 9932, negLit 1785]),
   (54784, [negLit 9929, posLit 27, posLit 9930, posLit 9934]),
   (54796, [posLit 9931, posLit 9932, posLit 9940]),
   (54810, [negLit 9934, negLit 9940, negLit 9924]),
   (56307, [negLit 42, negLit 42, posLit 10248]),
   (56308, [posLit 42, posLit 42, posLit 10248]),
   (56310, [negLit 10248, negLit 42, negLit 10249]),
   (56311, [negLit 10248, posLit 42, posLit 10249]),
   (56315, [negLit 42, posLit 43, negLit 10250]),
   (56321, [negLit 42, posLit 10250, posLit 10251]),
   (56324, [negLit 10251, posLit 43, negLit 10252]),
   (56328, [posLit 760, posLit 55, negLit 10249]),
   (56329, [posLit 760, posLit 55, posLit 10252]),
   (56332, [posLit 760, negLit 55, posLit 10249]),
   (58232, [negLit 43, negLit 44, posLit 10637]),
   (59106, [negLit 44, posLit 53, posLit 464, posLit 10814]),
   (59108, [negLit 43, posLit 53, posLit 10815]),
   (59114, [negLit 10637, negLit 10814, negLit 10816]),
   (59121, [posLit 10816, negLit 10815, negLit 10817]),
   (59142, [negLit 10822, posLit 769]),
   (59147, [posLit 10823, negLit 770, posLit 1875]),
   (59149, [negLit 10824, posLit 1785]),
   (59156, [posLit 10822, negLit 10823, negLit 87, posLit 10828]),
   (59161, [posLit 10824, posLit 10831]),
   (59180, [negLit 10828, negLit 10831, posLit 10817])]

theorem ok03 : Block 3 8718 11500 48775 62441 rows03 :=
  checked (show KPos.checkCut 3 8718 11500 48775 62441 rows03 = true by
    rw [← KPos.Quick.fast_eq]
    decide +kernel)

end Db666.ThetaT.LBatch.Q.K
