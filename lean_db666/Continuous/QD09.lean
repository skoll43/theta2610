import QDQuick

/-! D2 cut 9. Kernel check of 53 selected clauses in rows 279808–283541. -/

namespace Db666.ThetaT.LBatch.Q

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def dRows09 : ClauseDB :=
  [(279810, [posLit 146, negLit 2, posLit 55388]),
   (279814, [posLit 146, negLit 3, posLit 55389]),
   (279816, [negLit 249, negLit 17, negLit 55390]),
   (279817, [negLit 249, posLit 17, posLit 55390]),
   (279819, [posLit 249, posLit 17, negLit 55390]),
   (279820, [negLit 249, negLit 18, negLit 55391]),
   (279823, [posLit 249, posLit 18, negLit 55391]),
   (279832, [negLit 862, posLit 56, negLit 55394]),
   (279833, [negLit 862, negLit 56, posLit 55394]),
   (279836, [negLit 862, posLit 67, negLit 55395]),
   (279837, [negLit 862, negLit 67, posLit 55395]),
   (279900, [negLit 1688, posLit 75, negLit 55411]),
   (279906, [posLit 1793, posLit 65, posLit 55412]),
   (279916, [negLit 1884, posLit 77, negLit 55415]),
   (279920, [negLit 55388, posLit 55390, negLit 55416]),
   (279925, [posLit 55388, posLit 55390, negLit 511, negLit 55416]),
   (279926, [posLit 55391, negLit 55389, posLit 55417]),
   (279928, [posLit 55391, posLit 55389, posLit 616, posLit 55417]),
   (279933, [posLit 55416, negLit 55417]),
   (280304, [negLit 55388, posLit 55412, negLit 55486]),
   (280310, [posLit 55413, negLit 55389, posLit 55487]),
   (280314, [negLit 55413, negLit 55389, negLit 628, posLit 55487]),
   (280316, [negLit 156, negLit 167, negLit 55488]),
   (280324, [negLit 55490, posLit 55488]),
   (280338, [posLit 55490, posLit 55486, negLit 55487]),
   (280439, [posLit 55390, posLit 55, posLit 55511]),
   (280444, [negLit 250, negLit 260, negLit 55512]),
   (280448, [negLit 55513, posLit 55512]),
   (280454, [posLit 249, posLit 19, negLit 55514]),
   (280455, [negLit 55513, posLit 55514, negLit 55511]),
   (280457, [posLit 55513, negLit 55511, posLit 55391]),
   (280461, [negLit 55390, posLit 55394, negLit 55515]),
   (280469, [posLit 55395, posLit 55391, posLit 632, posLit 55516]),
   (280474, [posLit 55515, negLit 55516]),
   (281237, [negLit 55659, posLit 433]),
   (281239, [posLit 55659, negLit 433, negLit 760]),
   (281240, [negLit 55659, posLit 43, posLit 55]),
   (281242, [posLit 55659, posLit 55, posLit 42]),
   (281245, [negLit 55659, negLit 43, negLit 42]),
   (281247, [negLit 55395, posLit 42, negLit 55660]),
   (281255, [negLit 851, negLit 852, negLit 55661]),
   (281257, [negLit 55662, posLit 55661]),
   (281265, [posLit 55662, negLit 55394, posLit 55660]),
   (283478, [posLit 55410, negLit 55412, posLit 56069]),
   (283479, [negLit 55410, negLit 55412, negLit 613, posLit 56069]),
   (283484, [negLit 55413, posLit 55411, negLit 56070]),
   (283486, [posLit 55413, posLit 55411, negLit 718, negLit 56070]),
   (283489, [negLit 56069, posLit 56070]),
   (283528, [negLit 55412, posLit 55414, negLit 56078]),
   (283531, [negLit 55412, negLit 55414, posLit 615, negLit 56078]),
   (283534, [posLit 55415, negLit 55413, posLit 56079]),
   (283536, [posLit 55415, posLit 55413, posLit 720, posLit 56079]),
   (283541, [posLit 56078, negLit 56079])]

theorem dOk09 : DQuick.fast 9 55388 56080 279807 283541 dRows09 = true := by
  decide +kernel

end Db666.ThetaT.LBatch.Q
