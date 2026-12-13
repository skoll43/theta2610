import QTriFast

/-!
# Triangle witnesses for the local proof of leaf 277

The rows retain their one-based input numbers. The kernel checks each
closed walk against the actual parity graphs and proves its odd parity
under the assignment falsifying the corresponding clause.
-/

namespace Db666.ThetaT.LBatch.Q

set_option maxRecDepth 65536
set_option maxHeartbeats 50000000

private def cuts0 : List (Nat × TCutWitness) :=
  [(486015, ⟨65, [negLit 1860, negLit 1697, negLit 1690, negLit 1657, posLit 148, posLit 157, posLit 828, posLit 1638, posLit 1641, posLit 1664, posLit 1850],
    [⟨1, 28, [], false⟩,
     ⟨28, 13, [.and2 (posLit 837) (negLit 1657), .and2 (posLit 1860) (negLit 1664), .xorAnd (posLit 185) (negLit 222) (posLit 1638)], true⟩,
     ⟨13, 60, [.and2 (posLit 837) (negLit 1690), .and2 (posLit 1860) (negLit 1697), .xorAnd (posLit 185) (negLit 222) (posLit 1641)], false⟩,
     ⟨60, 3, [.and2 (posLit 828) (posLit 568), .and2 (posLit 1850) (negLit 614), .xorAnd (negLit 148) (negLit 157) (posLit 522)], false⟩,
     ⟨3, 18, [.and2 (posLit 828) (negLit 527), .and2 (posLit 1850) (negLit 537), .xorAnd (negLit 148) (negLit 157) (posLit 511)], false⟩,
     ⟨18, 1, [], false⟩]⟩),
   (491895, ⟨156, [negLit 1860, negLit 1714, negLit 1657, negLit 837, negLit 745, negLit 732, posLit 187, posLit 222, posLit 824, posLit 1643, posLit 1644, posLit 1656, posLit 1721],
    [⟨0, 26, [.and2 (negLit 732) (posLit 178), .and2 (posLit 837) (posLit 187), .xorAnd (negLit 1643) (negLit 1644) (posLit 222)], false⟩,
     ⟨26, 15, [.and2 (posLit 824) (negLit 1852), .xorAnd (posLit 1714) (posLit 1721) (negLit 1860)], false⟩,
     ⟨15, 1, [.lit (posLit 824), .xor2 (posLit 1714) (posLit 1721)], true⟩,
     ⟨1, 2, [.lit (negLit 745), .xor2 (negLit 1656) (negLit 1657)], true⟩,
     ⟨2, 0, [.lit (negLit 732), .lit (posLit 837), .xor2 (negLit 1643) (negLit 1644)], true⟩]⟩),
   (491896, ⟨156, [negLit 1860, negLit 1714, negLit 1657, negLit 1644, negLit 745, negLit 732, posLit 222, posLit 824, posLit 837, posLit 1643, posLit 1656, posLit 1721],
    [⟨0, 26, [.and2 (negLit 732) (posLit 178), .and2 (posLit 837) (posLit 187), .xorAnd (negLit 1643) (negLit 1644) (posLit 222)], false⟩,
     ⟨26, 15, [.and2 (posLit 824) (negLit 1852), .xorAnd (posLit 1714) (posLit 1721) (negLit 1860)], false⟩,
     ⟨15, 1, [.lit (posLit 824), .xor2 (posLit 1714) (posLit 1721)], true⟩,
     ⟨1, 2, [.lit (negLit 745), .xor2 (negLit 1656) (negLit 1657)], true⟩,
     ⟨2, 0, [.lit (negLit 732), .lit (posLit 837), .xor2 (negLit 1643) (negLit 1644)], true⟩]⟩)]

private theorem valid0 : verifyAllTCuts quickGraphs (cuts0.map Prod.snd) = true := by
  decide +kernel

private def cuts1 : List (Nat × TCutWitness) :=
  [(497520, ⟨186, [negLit 1833, negLit 1243, negLit 1242, negLit 1239, negLit 298, negLit 288, negLit 287, posLit 303, posLit 1137, posLit 1659, posLit 1764],
    [⟨8, 94, [.and2 (negLit 1239) (posLit 1096), .xorAnd (negLit 287) (negLit 288) (posLit 1033)], false⟩,
     ⟨94, 14, [.and2 (posLit 1138) (negLit 1833), .and2 (negLit 1243) (negLit 1834), .xorAnd (posLit 299) (posLit 304) (posLit 1764)], false⟩,
     ⟨14, 13, [.lit (posLit 1137), .lit (negLit 1242), .xor2 (posLit 298) (posLit 303)], true⟩,
     ⟨13, 93, [.and2 (posLit 1137) (negLit 1728), .and2 (negLit 1242) (negLit 1729), .xorAnd (posLit 298) (posLit 303) (posLit 1659)], false⟩,
     ⟨93, 8, [.and2 (negLit 1239) (posLit 1095), .xorAnd (negLit 287) (negLit 288) (posLit 1032)], false⟩]⟩),
   (508155, ⟨186, [negLit 1244, negLit 1243, negLit 1239, negLit 299, negLit 288, negLit 287, posLit 304, posLit 1138, posLit 1139, posLit 1764],
    [⟨8, 95, [.and2 (negLit 1239) (posLit 1097), .xorAnd (negLit 287) (negLit 288) (posLit 1034)], false⟩,
     ⟨95, 15, [.and2 (posLit 1139) (negLit 1918), .and2 (negLit 1244) (negLit 1919)], false⟩,
     ⟨15, 14, [.lit (posLit 1138), .lit (negLit 1243), .xor2 (posLit 299) (posLit 304)], true⟩,
     ⟨14, 94, [.and2 (posLit 1138) (negLit 1833), .and2 (negLit 1243) (negLit 1834), .xorAnd (posLit 299) (posLit 304) (posLit 1764)], false⟩,
     ⟨94, 8, [.and2 (negLit 1239) (posLit 1096), .xorAnd (negLit 287) (negLit 288) (posLit 1033)], false⟩]⟩),
   (521861, ⟨58, [negLit 1837, negLit 1821, negLit 1611, negLit 1112, negLit 1033, posLit 893, posLit 895, posLit 1552, posLit 1558, posLit 1626, posLit 1762, posLit 1769, posLit 1922],
    [⟨6, 84, [.xorAnd (posLit 1027) (negLit 1091) (posLit 895)], false⟩,
     ⟨84, 14, [.and2 (posLit 293) (posLit 1762), .xorAnd (posLit 1033) (negLit 1112) (negLit 1821)], false⟩,
     ⟨14, 106, [.and2 (posLit 293) (posLit 1769), .xorAnd (posLit 1033) (negLit 1112) (posLit 1837)], true⟩,
     ⟨106, 12, [.and2 (posLit 291) (posLit 1558), .and2 (posLit 1922) (negLit 1637), .xorAnd (posLit 1031) (negLit 1109) (posLit 1626)], false⟩,
     ⟨12, 82, [.and2 (posLit 291) (posLit 1552), .and2 (posLit 1922) (negLit 1616), .xorAnd (posLit 1031) (negLit 1109) (negLit 1611)], false⟩,
     ⟨82, 6, [.xorAnd (posLit 1027) (negLit 1091) (posLit 893)], false⟩]⟩)]

private theorem valid1 : verifyAllTCuts quickGraphs (cuts1.map Prod.snd) = true := by
  decide +kernel

private def cuts2 : List (Nat × TCutWitness) :=
  [(532651, ⟨89, [negLit 1754, negLit 221, posLit 223, posLit 308, posLit 314, posLit 1334, posLit 1336, posLit 1425, posLit 1427, posLit 1767],
    [⟨10, 102, [.and2 (negLit 212) (posLit 1336), .and2 (posLit 308) (posLit 1349), .xorAnd (posLit 1754) (posLit 1767) (posLit 1427)], false⟩,
     ⟨102, 15, [.and2 (posLit 223) (posLit 1857)], false⟩,
     ⟨15, 106, [.and2 (posLit 223) (posLit 1860)], false⟩,
     ⟨106, 13, [.and2 (negLit 221) (posLit 1651), .and2 (posLit 314) (posLit 1664)], false⟩,
     ⟨13, 101, [.and2 (negLit 221) (posLit 1649), .and2 (posLit 314) (posLit 1662)], false⟩,
     ⟨101, 10, [.and2 (negLit 212) (posLit 1334), .and2 (posLit 308) (posLit 1347), .xorAnd (posLit 1754) (posLit 1767) (negLit 1425)], true⟩]⟩),
   (543309, ⟨269, [negLit 1743, negLit 1307, negLit 1306, negLit 1244, negLit 1243, negLit 286, posLit 304, posLit 929, posLit 992, posLit 1218, posLit 1225, posLit 1750, posLit 1853],
    [⟨0, 87, [.and2 (posLit 1750) (negLit 991), .and2 (negLit 1853) (negLit 992)], true⟩,
     ⟨87, 10, [.and2 (posLit 1753) (negLit 1306), .and2 (negLit 1856) (negLit 1307), .xorAnd (negLit 207) (negLit 208) (posLit 1225)], false⟩,
     ⟨10, 24, [.and2 (posLit 1753) (negLit 1243), .and2 (negLit 1856) (negLit 1244), .xorAnd (negLit 207) (negLit 208) (posLit 1218)], false⟩,
     ⟨24, 2, [.and2 (posLit 1743) (negLit 304)], true⟩,
     ⟨2, 21, [.and2 (posLit 1743) (negLit 286)], false⟩,
     ⟨21, 0, [.and2 (posLit 1750) (negLit 928), .and2 (negLit 1853) (negLit 929)], true⟩]⟩),
   (556653, ⟨89, [negLit 1766, negLit 1753, negLit 1242, negLit 304, negLit 221, posLit 223, posLit 314, posLit 1229, posLit 1231, posLit 1244],
    [⟨9, 99, [.and2 (negLit 207) (posLit 1231), .and2 (posLit 304) (posLit 1244), .xorAnd (posLit 1753) (posLit 1766) (posLit 1322)], false⟩,
     ⟨99, 15, [.and2 (posLit 223) (posLit 1856)], false⟩,
     ⟨15, 106, [.and2 (posLit 223) (posLit 1860)], false⟩,
     ⟨106, 13, [.and2 (negLit 221) (posLit 1651), .and2 (posLit 314) (posLit 1664)], false⟩,
     ⟨13, 98, [.and2 (negLit 221) (posLit 1648), .and2 (posLit 314) (posLit 1661)], false⟩,
     ⟨98, 9, [.and2 (negLit 207) (posLit 1229), .and2 (posLit 304) (posLit 1242), .xorAnd (posLit 1753) (posLit 1766) (negLit 1320)], true⟩]⟩)]

private theorem valid2 : verifyAllTCuts quickGraphs (cuts2.map Prod.snd) = true := by
  decide +kernel

private def cuts3 : List (Nat × TCutWitness) :=
  [(566684, ⟨82, [negLit 1302, negLit 1034, negLit 288, posLit 923, posLit 929, posLit 1021, posLit 1225, posLit 1231, posLit 1312, posLit 1853, posLit 1856, posLit 1911, posLit 1919],
    [⟨0, 85, [.and2 (posLit 279) (posLit 929)], false⟩,
     ⟨85, 15, [.and2 (posLit 195) (posLit 1853), .xorAnd (posLit 1021) (posLit 1034) (negLit 1911)], true⟩,
     ⟨15, 96, [.and2 (posLit 195) (posLit 1856), .xorAnd (posLit 1021) (posLit 1034) (posLit 1919)], false⟩,
     ⟨96, 9, [.and2 (posLit 189) (posLit 1231), .and2 (negLit 288) (posLit 1244), .xorAnd (posLit 1015) (posLit 1028) (posLit 1312)], false⟩,
     ⟨9, 79, [.and2 (posLit 189) (posLit 1225), .and2 (negLit 288) (posLit 1238), .xorAnd (posLit 1015) (posLit 1028) (negLit 1302)], false⟩,
     ⟨79, 0, [.and2 (posLit 279) (posLit 923)], false⟩]⟩),
   (567910, ⟨73, [negLit 1856, negLit 1766, negLit 1753, negLit 1749, negLit 1244, negLit 1237, negLit 1231, negLit 1224, negLit 906, negLit 833, posLit 1762],
    [⟨0, 26, [.and2 (negLit 833) (posLit 186), .and2 (negLit 1856) (negLit 223), .xorAnd (negLit 1224) (negLit 1231) (posLit 207)], false⟩,
     ⟨26, 14, [.and2 (posLit 906) (negLit 1749), .xorAnd (posLit 1300) (negLit 1322) (negLit 1753)], false⟩,
     ⟨14, 39, [.and2 (posLit 906) (negLit 1762), .xorAnd (posLit 1300) (negLit 1322) (negLit 1766)], true⟩,
     ⟨39, 1, [.xorAnd (negLit 1237) (negLit 1244) (posLit 304)], false⟩,
     ⟨1, 0, [.lit (negLit 833), .lit (negLit 1856), .xor2 (negLit 1224) (negLit 1231)], false⟩]⟩),
   (574767, ⟨65, [negLit 1860, negLit 1727, negLit 1657, posLit 830, posLit 1638, posLit 1645, posLit 1664, posLit 1715, posLit 1853],
    [⟨0, 85, [.and2 (posLit 830) (posLit 977), .and2 (posLit 1853) (negLit 1006)], false⟩,
     ⟨85, 13, [.and2 (posLit 837) (posLit 1715), .and2 (posLit 1860) (negLit 1727), .xorAnd (posLit 185) (negLit 222) (posLit 1645)], false⟩,
     ⟨13, 28, [.and2 (posLit 837) (negLit 1657), .and2 (posLit 1860) (negLit 1664), .xorAnd (posLit 185) (negLit 222) (posLit 1638)], true⟩,
     ⟨28, 1, [], false⟩,
     ⟨1, 21, [], false⟩,
     ⟨21, 0, [.and2 (posLit 830) (negLit 921), .and2 (posLit 1853) (negLit 929)], false⟩]⟩)]

private theorem valid3 : verifyAllTCuts quickGraphs (cuts3.map Prod.snd) = true := by
  decide +kernel

private def cuts4 : List (Nat × TCutWitness) :=
  [(574788, ⟨208, [negLit 1733, negLit 1661, negLit 1659, negLit 1415, negLit 1413, negLit 1029, negLit 1028, negLit 303, negLit 295, negLit 294, posLit 287, posLit 307, posLit 1239, posLit 1728],
    [⟨2, 33, [.and2 (negLit 1239) (negLit 294), .and2 (posLit 1344) (negLit 295), .xorAnd (negLit 1028) (negLit 1029) (posLit 287)], false⟩,
     ⟨33, 9, [.and2 (negLit 1413) (negLit 1134)], false⟩,
     ⟨9, 96, [.and2 (negLit 1413) (posLit 1205)], false⟩,
     ⟨96, 13, [.and2 (posLit 1310) (negLit 1733), .and2 (negLit 1415) (negLit 1734), .xorAnd (posLit 1095) (posLit 1100) (posLit 1728)], false⟩,
     ⟨13, 36, [.and2 (posLit 1310) (negLit 1661), .and2 (negLit 1415) (negLit 1662), .xorAnd (posLit 1095) (posLit 1100) (negLit 1659)], false⟩,
     ⟨36, 2, [.and2 (negLit 1239) (posLit 303), .and2 (posLit 1344) (posLit 307), .xorAnd (negLit 1028) (negLit 1029) (posLit 292)], true⟩]⟩),
   (577838, ⟨89, [negLit 1766, negLit 1753, negLit 1320, negLit 1244, negLit 304, negLit 221, negLit 207, posLit 223, posLit 314, posLit 1242],
    [⟨9, 98, [.and2 (negLit 207) (posLit 1229), .and2 (posLit 304) (posLit 1242), .xorAnd (posLit 1753) (posLit 1766) (negLit 1320)], false⟩,
     ⟨98, 13, [.and2 (negLit 221) (posLit 1648), .and2 (posLit 314) (posLit 1661)], false⟩,
     ⟨13, 106, [.and2 (negLit 221) (posLit 1651), .and2 (posLit 314) (posLit 1664)], false⟩,
     ⟨106, 15, [.and2 (posLit 223) (posLit 1860)], false⟩,
     ⟨15, 99, [.and2 (posLit 223) (posLit 1856)], false⟩,
     ⟨99, 9, [.and2 (negLit 207) (posLit 1231), .and2 (posLit 304) (posLit 1244), .xorAnd (posLit 1753) (posLit 1766) (posLit 1322)], true⟩]⟩),
   (585284, ⟨89, [negLit 1767, negLit 1754, negLit 1347, negLit 308, negLit 221, negLit 212, posLit 223, posLit 314, posLit 1349],
    [⟨10, 102, [.and2 (negLit 212) (posLit 1336), .and2 (posLit 308) (posLit 1349), .xorAnd (posLit 1754) (posLit 1767) (posLit 1427)], false⟩,
     ⟨102, 15, [.and2 (posLit 223) (posLit 1857)], false⟩,
     ⟨15, 106, [.and2 (posLit 223) (posLit 1860)], false⟩,
     ⟨106, 13, [.and2 (negLit 221) (posLit 1651), .and2 (posLit 314) (posLit 1664)], false⟩,
     ⟨13, 101, [.and2 (negLit 221) (posLit 1649), .and2 (posLit 314) (posLit 1662)], false⟩,
     ⟨101, 10, [.and2 (negLit 212) (posLit 1334), .and2 (posLit 308) (posLit 1347), .xorAnd (posLit 1754) (posLit 1767) (negLit 1425)], true⟩]⟩)]

private theorem valid4 : verifyAllTCuts quickGraphs (cuts4.map Prod.snd) = true := by
  decide +kernel

private def selected : List (Nat × TCutWitness) :=
  cuts0 ++ (cuts1 ++ (cuts2 ++ (cuts3 ++ (cuts4))))

def tRows : ClauseDB := selected.map fun p => (p.1, p.2.clause)

private theorem verified : verifyAllTCuts graphs (selected.map Prod.snd) = true := by
  rw [← quickGraphs_eq]
  unfold selected verifyAllTCuts
  simp only [List.map_append, List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨valid0, Bool.and_eq_true_iff.mpr ⟨valid1, Bool.and_eq_true_iff.mpr ⟨valid2, Bool.and_eq_true_iff.mpr ⟨valid3, valid4⟩⟩⟩⟩

theorem tri_sat {a : Assign} (h : SatisfiesAllTris a graphs) : dbEval a tRows = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  exact verifyAllTCuts_sound verified a h p.2 (List.mem_map_of_mem hp)

end Db666.ThetaT.LBatch.Q
