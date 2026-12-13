import QDQuick

/-! D2 cut 2. Kernel check of 67 selected clauses in rows 256008–259275. -/

namespace Db666.ThetaT.LBatch.W

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def dRows02 : ClauseDB :=
  [(256018, [posLit 540, negLit 29, posLit 50989]),
   (256023, [posLit 540, posLit 57, negLit 50990]),
   (256033, [negLit 750, posLit 31, posLit 50993]),
   (256036, [negLit 750, negLit 78, negLit 50994]),
   (256042, [posLit 842, negLit 32, posLit 50995]),
   (256047, [posLit 842, posLit 88, negLit 50996]),
   (256052, [negLit 1145, posLit 97, negLit 50998]),
   (256053, [negLit 1145, negLit 97, posLit 50998]),
   (256057, [negLit 1250, posLit 35, posLit 50999]),
   (256059, [posLit 1250, posLit 35, negLit 50999]),
   (256064, [negLit 1355, negLit 36, negLit 51001]),
   (256068, [negLit 1355, posLit 99, negLit 51002]),
   (256084, [negLit 1565, posLit 101, negLit 51006]),
   (256106, [posLit 1865, negLit 41, posLit 51011]),
   (256111, [posLit 1865, negLit 104, negLit 51012]),
   (256635, [posLit 51108, posLit 466, posLit 1035]),
   (256637, [negLit 51108, negLit 46, negLit 45]),
   (256640, [negLit 51108, posLit 46, posLit 33]),
   (256806, [posLit 51012, negLit 45, negLit 941, negLit 51137]),
   (256812, [posLit 1861, negLit 1876, negLit 51138]),
   (256814, [negLit 51139, posLit 51138]),
   (256822, [posLit 51139, negLit 51011, posLit 51137]),
   (257014, [negLit 50989, negLit 51001, negLit 334, negLit 51175]),
   (257019, [posLit 51002, posLit 50990, posLit 947, posLit 51176]),
   (257036, [posLit 540, negLit 1355, posLit 51180]),
   (257041, [negLit 51180, posLit 61, negLit 51181]),
   (257045, [posLit 51179, posLit 51175, negLit 51176]),
   (257047, [negLit 51179, posLit 51181, negLit 51176]),
   (257788, [negLit 50993, posLit 51005, negLit 51320]),
   (257791, [negLit 50993, negLit 51005, negLit 357, negLit 51320]),
   (257796, [posLit 51006, posLit 50994, posLit 968, posLit 51321]),
   (257803, [posLit 756, posLit 786, negLit 51322]),
   (257808, [negLit 51324, posLit 51322]),
   (257822, [posLit 51324, posLit 51320, negLit 51321]),
   (257936, [negLit 50995, posLit 33, negLit 51348]),
   (257944, [posLit 843, negLit 881, posLit 51349]),
   (257948, [posLit 51350, negLit 51349, posLit 1039]),
   (257951, [posLit 842, negLit 89, posLit 51351]),
   (257957, [negLit 51350, negLit 51351, posLit 51348]),
   (257998, [negLit 50995, negLit 50999, posLit 363, posLit 51359]),
   (258003, [negLit 51000, posLit 50996, negLit 51360]),
   (258005, [posLit 51000, posLit 50996, negLit 973, negLit 51360]),
   (258012, [negLit 1249, posLit 1295, negLit 51362]),
   (258017, [negLit 51363, posLit 51362]),
   (258029, [posLit 51363, negLit 51359, posLit 51360]),
   (258401, [negLit 50997, posLit 50999, negLit 51432]),
   (258406, [posLit 50997, posLit 50999, posLit 378, negLit 51432]),
   (258407, [posLit 51000, negLit 50998, posLit 51433]),
   (258411, [negLit 51000, negLit 50998, negLit 980, posLit 51433]),
   (258414, [posLit 51432, negLit 51433]),
   (258601, [posLit 50997, negLit 51011, posLit 51469]),
   (258602, [negLit 50997, negLit 51011, posLit 384, posLit 51469]),
   (258609, [posLit 51012, posLit 50998, negLit 986, negLit 51470]),
   (258613, [negLit 1151, posLit 1202, posLit 51471]),
   (258618, [posLit 1867, negLit 1912, posLit 51472]),
   (258622, [posLit 51473, negLit 51471, negLit 51472]),
   (258624, [negLit 1145, posLit 1865, posLit 51474]),
   (258629, [negLit 51474, negLit 117, posLit 51475]),
   (258632, [negLit 51473, negLit 51475, posLit 51470]),
   (258633, [posLit 51473, negLit 51469, posLit 51470]),
   (258962, [posLit 51001, negLit 51011, posLit 51536]),
   (258963, [negLit 51001, negLit 51011, posLit 395, posLit 51536]),
   (258970, [posLit 51012, posLit 51002, negLit 997, negLit 51537]),
   (258985, [negLit 1355, posLit 1865, posLit 51541]),
   (258990, [negLit 51541, negLit 126, posLit 51542]),
   (258993, [negLit 51540, negLit 51542, posLit 51537]),
   (258994, [posLit 51540, negLit 51536, posLit 51537])]

theorem dOk02 : Q.DQuick.fast 2 50987 51593 256007 259275 dRows02 = true := by
  decide +kernel

end Db666.ThetaT.LBatch.W
