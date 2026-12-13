import QKBase

/-! K cut 5. Check 47 requested clauses in rows 76341–90247. -/

namespace Db666.ThetaT.LBatch.Q.K

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

def rows05 : ClauseDB :=
  [(76364, [negLit 18, negLit 67, negLit 14352]),
   (76365, [posLit 18, negLit 67, negLit 632, posLit 14352]),
   (76367, [negLit 18, posLit 67, posLit 632, posLit 14352]),
   (76369, [negLit 67, posLit 77, posLit 14353]),
   (76380, [negLit 18, posLit 77, negLit 642, negLit 14354]),
   (76381, [posLit 14352, negLit 14353, posLit 14354]),
   (80150, [negLit 3, negLit 67, negLit 15141]),
   (80151, [posLit 3, negLit 67, negLit 619, posLit 15141]),
   (80153, [negLit 3, posLit 67, posLit 619, posLit 15141]),
   (80155, [posLit 3, negLit 18, posLit 15142]),
   (80156, [negLit 3, posLit 18, negLit 15142]),
   (80158, [posLit 3, posLit 18, posLit 616, negLit 15142]),
   (80160, [negLit 3, negLit 18, negLit 616, negLit 15142]),
   (80161, [negLit 14352, posLit 15141, negLit 15143]),
   (80162, [negLit 14352, negLit 15141, posLit 15143]),
   (80164, [posLit 14352, negLit 15141, negLit 15143]),
   (80166, [negLit 15143, posLit 15142, posLit 15144]),
   (80167, [posLit 15143, negLit 15142, posLit 15144]),
   (80168, [posLit 15143, posLit 15142, negLit 15144]),
   (80169, [negLit 18, posLit 67, posLit 15145]),
   (80170, [posLit 18, negLit 67, negLit 15145]),
   (80172, [negLit 18, negLit 67, posLit 632, negLit 15145]),
   (80175, [negLit 14352, posLit 15145, negLit 15146]),
   (80176, [negLit 14352, negLit 15145, posLit 15146]),
   (80177, [posLit 14352, posLit 15145, posLit 15146]),
   (80179, [negLit 15146, negLit 18, negLit 15147]),
   (80182, [posLit 15146, posLit 18, negLit 15147]),
   (80183, [negLit 15148, negLit 829]),
   (80184, [negLit 15148, posLit 159]),
   (80185, [posLit 15148, posLit 829, negLit 159]),
   (80188, [posLit 15148, negLit 15144, posLit 15147]),
   (80190, [negLit 15148, negLit 5, posLit 15144]),
   (83252, [negLit 3, posLit 18, negLit 616, negLit 15776]),
   (83423, [posLit 15776, posLit 18, negLit 15812]),
   (83426, [posLit 15812, negLit 3, posLit 15813]),
   (83448, [negLit 15818, posLit 159]),
   (83455, [posLit 158, posLit 15818, posLit 15821]),
   (83460, [posLit 260, posLit 19, posLit 15824]),
   (83472, [negLit 15821, negLit 15824, negLit 15813]),
   (85478, [posLit 42, negLit 67, posLit 16236]),
   (85482, [negLit 42, negLit 67, posLit 655, posLit 16236]),
   (85485, [negLit 16237, posLit 852]),
   (85494, [negLit 433, negLit 43, posLit 16237, posLit 16241]),
   (85497, [posLit 55, posLit 862, posLit 16244]),
   (85498, [posLit 55, negLit 862, negLit 56, posLit 16245]),
   (85528, [negLit 16241, negLit 16244, negLit 42, negLit 16236]),
   (85530, [negLit 16241, negLit 16245, negLit 16236])]

theorem ok05 : Block 5 14349 17200 76340 90247 rows05 :=
  checked (show KPos.checkCut 5 14349 17200 76340 90247 rows05 = true by
    rw [← KPos.Quick.fast_eq]
    decide +kernel)

end Db666.ThetaT.LBatch.Q.K
