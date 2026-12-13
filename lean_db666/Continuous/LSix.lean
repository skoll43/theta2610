import TDatabase

/-! The six T witnesses used by the local proofs, with original clause numbers. -/

namespace Db666.ThetaT.LBatch

def selected : List (Nat × TCutWitness) :=
  [
  (490451, ⟨65, [negLit 1852, negLit 1850, negLit 560, negLit 550, negLit 527, posLit 169, posLit 178, posLit 511, posLit 513, posLit 537, posLit 721, posLit 747, posLit 780],
    [⟨1, 20, [], false⟩,
     ⟨20, 5, [.and2 (posLit 1852) (negLit 747), .xorAnd (negLit 169) (negLit 178) (posLit 721)], true⟩,
     ⟨5, 52, [.and2 (posLit 1852) (negLit 780), .xorAnd (negLit 169) (negLit 178) (posLit 724)], true⟩,
     ⟨52, 3, [.and2 (posLit 828) (negLit 550), .and2 (posLit 1850) (negLit 560), .xorAnd (negLit 148) (negLit 157) (posLit 513)], false⟩,
     ⟨3, 18, [.and2 (posLit 828) (negLit 527), .and2 (posLit 1850) (negLit 537), .xorAnd (negLit 148) (negLit 157) (posLit 511)], true⟩,
     ⟨18, 1, [], false⟩]⟩),
  (504692, ⟨102, [negLit 1883, negLit 1873, negLit 1872, negLit 1706, negLit 1666, negLit 719, negLit 614, posLit 339, posLit 404, posLit 444, posLit 509, posLit 547, posLit 652, posLit 1667, posLit 1862],
    [⟨3, 49, [.and2 (negLit 339) (posLit 547), .xorAnd (posLit 1862) (posLit 1873) (negLit 614)], false⟩,
     ⟨49, 13, [.and2 (negLit 404) (posLit 1666), .and2 (posLit 509) (posLit 1677), .xorAnd (posLit 1872) (posLit 1883) (negLit 1697)], true⟩,
     ⟨13, 59, [.and2 (negLit 404) (posLit 1667), .and2 (posLit 509) (posLit 1678), .xorAnd (posLit 1872) (posLit 1883) (negLit 1706)], false⟩,
     ⟨59, 4, [.and2 (negLit 350) (posLit 652), .and2 (posLit 444) (posLit 663), .xorAnd (posLit 1863) (posLit 1874) (negLit 719)], false⟩,
     ⟨4, 3, [.lit (negLit 339), .xor2 (posLit 1862) (posLit 1873)], false⟩]⟩),
  (516302, ⟨275, [negLit 1750, negLit 928, negLit 747, negLit 746, negLit 738, negLit 734, negLit 733, negLit 725, negLit 278, posLit 270, posLit 929, posLit 1853],
    [⟨0, 19, [.and2 (negLit 1750) (negLit 177), .and2 (posLit 1853) (negLit 178)], false⟩,
     ⟨19, 6, [.and2 (negLit 1813) (negLit 733), .and2 (posLit 1903) (negLit 734), .xorAnd (negLit 970) (negLit 971) (negLit 725)], false⟩,
     ⟨6, 32, [.and2 (negLit 1813) (negLit 746), .and2 (posLit 1903) (negLit 747), .xorAnd (negLit 970) (negLit 971) (negLit 738)], false⟩,
     ⟨32, 2, [.and2 (negLit 1763) (negLit 278), .xorAnd (negLit 928) (negLit 929) (negLit 270)], true⟩,
     ⟨2, 0, [.lit (negLit 1750), .lit (posLit 1853)], false⟩]⟩),
  (519908, ⟨145, [negLit 837, posLit 158, posLit 159, posLit 176, posLit 185, posLit 627, posLit 632, posLit 673, posLit 721, posLit 732, posLit 829],
    [⟨2, 27, [.and2 (posLit 721) (posLit 277)], false⟩,
     ⟨27, 13, [.and2 (posLit 732) (negLit 1656), .and2 (negLit 837) (negLit 1657), .xorAnd (posLit 176) (posLit 185) (posLit 1638)], false⟩,
     ⟨13, 68, [.and2 (posLit 732) (negLit 1698), .and2 (negLit 837) (negLit 1699), .xorAnd (posLit 176) (posLit 185) (posLit 1642)], false⟩,
     ⟨68, 5, [.and2 (negLit 829) (posLit 673), .xorAnd (negLit 158) (negLit 159) (posLit 627)], false⟩,
     ⟨5, 19, [.and2 (negLit 829) (negLit 632), .xorAnd (negLit 158) (negLit 159) (posLit 616)], true⟩,
     ⟨19, 2, [.and2 (posLit 721) (negLit 260)], false⟩]⟩),
  (539039, ⟨43, [negLit 1895, negLit 1721, negLit 1700, negLit 1699, negLit 887, negLit 872, negLit 684, negLit 642, posLit 261, posLit 640, posLit 682, posLit 919, posLit 929, posLit 954, posLit 979, posLit 1655, posLit 1664, posLit 1727],
    [⟨4, 68, [.and2 (negLit 261) (posLit 640), .and2 (negLit 872) (posLit 673), .xorAnd (posLit 919) (negLit 954) (posLit 682)], false⟩,
     ⟨68, 13, [.and2 (posLit 285) (posLit 1655), .and2 (posLit 887) (negLit 1699), .xorAnd (posLit 927) (posLit 977) (negLit 1700)], false⟩,
     ⟨13, 107, [.and2 (posLit 285) (posLit 1664), .and2 (posLit 887) (posLit 1721), .xorAnd (posLit 927) (posLit 977) (posLit 1727)], true⟩,
     ⟨107, 15, [.xorAnd (posLit 929) (posLit 979) (posLit 1917)], false⟩,
     ⟨15, 70, [.xorAnd (posLit 929) (posLit 979) (negLit 1895)], false⟩,
     ⟨70, 4, [.and2 (negLit 261) (posLit 642), .and2 (negLit 872) (posLit 675), .xorAnd (posLit 919) (negLit 954) (posLit 684)], false⟩]⟩),
  (552292, ⟨51, [negLit 1761, negLit 747, negLit 737, negLit 559, negLit 550, negLit 537, posLit 259, posLit 278, posLit 526, posLit 570, posLit 615, posLit 825, posLit 1812],
    [⟨3, 50, [.and2 (negLit 259) (posLit 526), .and2 (negLit 871) (negLit 550), .xorAnd (posLit 1759) (negLit 1795) (negLit 559)], false⟩,
     ⟨50, 5, [.and2 (negLit 278) (posLit 737), .xorAnd (posLit 1761) (negLit 1812) (negLit 779)], true⟩,
     ⟨5, 77, [.and2 (negLit 278) (posLit 747), .xorAnd (posLit 1761) (negLit 1812) (posLit 825)], true⟩,
     ⟨77, 15, [], false⟩,
     ⟨15, 59, [], false⟩,
     ⟨59, 3, [.and2 (negLit 259) (posLit 537), .and2 (negLit 871) (posLit 570), .xorAnd (posLit 1759) (negLit 1795) (posLit 615)], true⟩]⟩)
  ]

def six := selected.map Prod.snd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem six_valid : verifyAllTCuts graphs six = true := by decide +kernel

end Db666.ThetaT.LBatch
