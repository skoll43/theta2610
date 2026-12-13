import QTriFast

/-!
# Triangle witnesses for the local proof of leaf 23

The rows retain their one-based input numbers. The kernel checks each
closed walk against the actual parity graphs and proves its odd parity
under the assignment falsifying the corresponding clause.
-/

namespace Db666.ThetaT.LBatch.W

set_option maxRecDepth 65536
set_option maxHeartbeats 50000000

private def cuts0 : List (Nat × TCutWitness) :=
  [(486396, ⟨261, [negLit 1819, negLit 1818, negLit 1423, negLit 821, negLit 820, negLit 818, negLit 817, negLit 814, negLit 813, posLit 1396, posLit 1712, posLit 1713, posLit 1817],
    [⟨11, 101, [.and2 (posLit 1712) (negLit 1422), .and2 (negLit 1817) (negLit 1423), .xorAnd (negLit 813) (negLit 814) (posLit 1396)], false⟩,
     ⟨101, 13, [.and2 (negLit 1819) (negLit 1635), .xorAnd (negLit 820) (negLit 821) (posLit 1607)], false⟩,
     ⟨13, 12, [.lit (posLit 1713), .lit (negLit 1818), .xor2 (negLit 817) (negLit 818)], false⟩,
     ⟨12, 11, [.lit (posLit 1712), .lit (negLit 1817), .xor2 (negLit 813) (negLit 814)], true⟩]⟩),
   (486411, ⟨261, [negLit 1819, negLit 1818, negLit 1712, negLit 1423, negLit 1422, negLit 821, negLit 820, negLit 818, negLit 817, negLit 814, posLit 813, posLit 1396, posLit 1713, posLit 1817],
    [⟨11, 101, [.and2 (posLit 1712) (negLit 1422), .and2 (negLit 1817) (negLit 1423), .xorAnd (negLit 813) (negLit 814) (posLit 1396)], false⟩,
     ⟨101, 13, [.and2 (negLit 1819) (negLit 1635), .xorAnd (negLit 820) (negLit 821) (posLit 1607)], false⟩,
     ⟨13, 12, [.lit (posLit 1713), .lit (negLit 1818), .xor2 (negLit 817) (negLit 818)], false⟩,
     ⟨12, 11, [.lit (posLit 1712), .lit (negLit 1817), .xor2 (negLit 813) (negLit 814)], true⟩]⟩),
   (486636, ⟨55, [negLit 1897, negLit 1126, negLit 1117, negLit 699, negLit 384, negLit 202, posLit 161, posLit 263, posLit 320, posLit 343, posLit 635, posLit 1151],
    [⟨0, 21, [.and2 (negLit 1851) (negLit 202), .xorAnd (negLit 616) (negLit 629) (posLit 161)], false⟩,
     ⟨21, 8, [.and2 (posLit 263) (negLit 1113), .and2 (posLit 1897) (negLit 1126), .xorAnd (posLit 635) (negLit 699) (negLit 1117)], false⟩,
     ⟨8, 32, [.and2 (posLit 263) (posLit 1127), .and2 (posLit 1897) (negLit 1151), .xorAnd (posLit 635) (negLit 699) (negLit 1142)], true⟩,
     ⟨32, 0, [.and2 (negLit 226) (posLit 320), .and2 (negLit 1863) (negLit 384), .xorAnd (posLit 630) (negLit 654) (posLit 343)], false⟩]⟩)]

private theorem valid0 : verifyAllTCuts Q.quickGraphs (cuts0.map Prod.snd) = true := by
  decide +kernel

private def cuts1 : List (Nat × TCutWitness) :=
  [(490296, ⟨81, [negLit 925, negLit 738, negLit 725, negLit 275, posLit 169, posLit 174, posLit 270, posLit 730, posLit 743, posLit 921, posLit 963],
    [⟨0, 62, [.and2 (negLit 270) (posLit 921), .xorAnd (posLit 725) (posLit 738) (posLit 963)], false⟩,
     ⟨62, 6, [.and2 (posLit 169) (posLit 830)], false⟩,
     ⟨6, 67, [.and2 (posLit 169) (posLit 835)], false⟩,
     ⟨67, 11, [.and2 (posLit 174) (posLit 1434), .and2 (negLit 275) (posLit 1447), .xorAnd (posLit 730) (posLit 743) (posLit 1497)], false⟩,
     ⟨11, 74, [.and2 (posLit 174) (posLit 1435), .and2 (negLit 275) (posLit 1448), .xorAnd (posLit 730) (posLit 743) (posLit 1498)], false⟩,
     ⟨74, 0, [.and2 (negLit 270) (posLit 925), .xorAnd (posLit 725) (posLit 738) (posLit 967)], true⟩]⟩),
   (492332, ⟨198, [negLit 1930, negLit 1926, negLit 1417, negLit 1413, negLit 1316, negLit 1106, negLit 1102, posLit 1207, posLit 1211, posLit 1312, posLit 1518, posLit 1519, posLit 1925, posLit 1929],
    [⟨8, 96, [.and2 (posLit 1312) (posLit 1093), .xorAnd (negLit 1918) (negLit 1919) (negLit 1106)], false⟩,
     ⟨96, 11, [.and2 (negLit 1211) (negLit 1518), .and2 (posLit 1316) (negLit 1519), .xorAnd (posLit 1926) (posLit 1930) (negLit 1522)], false⟩,
     ⟨11, 10, [.lit (negLit 1207), .xor2 (posLit 1925) (posLit 1929)], true⟩,
     ⟨10, 95, [.and2 (negLit 1207) (negLit 1413), .xorAnd (posLit 1925) (posLit 1929) (negLit 1417)], false⟩,
     ⟨95, 8, [.and2 (posLit 1312) (posLit 1092), .xorAnd (negLit 1918) (negLit 1919) (negLit 1102)], false⟩]⟩),
   (497536, ⟨278, [negLit 1906, negLit 1823, negLit 1301, negLit 1294, negLit 1244, negLit 741, negLit 278, posLit 273, posLit 746, posLit 747, posLit 1243, posLit 1293, posLit 1300, posLit 1766, posLit 1816],
    [⟨1, 7, [.lit (negLit 1823), .xor2 (negLit 1300) (negLit 1301)], true⟩,
     ⟨7, 6, [.lit (negLit 1816), .lit (posLit 1906), .xor2 (negLit 1293) (negLit 1294)], true⟩,
     ⟨6, 31, [.and2 (negLit 1816) (negLit 746), .and2 (posLit 1906) (negLit 747), .xorAnd (negLit 1293) (negLit 1294) (negLit 741)], false⟩,
     ⟨31, 2, [.and2 (negLit 1766) (negLit 278), .xorAnd (negLit 1243) (negLit 1244) (negLit 273)], true⟩,
     ⟨2, 1, [.lit (negLit 1766), .xor2 (negLit 1243) (negLit 1244)], false⟩]⟩)]

private theorem valid1 : verifyAllTCuts Q.quickGraphs (cuts1.map Prod.snd) = true := by
  decide +kernel

private def cuts2 : List (Nat × TCutWitness) :=
  [(500845, ⟨56, [negLit 1907, negLit 742, negLit 213, posLit 169, posLit 173, posLit 187, posLit 274, posLit 815, posLit 1336, posLit 1392, posLit 1406, posLit 1852],
    [⟨0, 23, [.and2 (negLit 1852) (negLit 213), .xorAnd (negLit 721) (negLit 734) (posLit 173)], false⟩,
     ⟨23, 10, [.and2 (posLit 274) (negLit 1323), .and2 (posLit 1907) (negLit 1336), .xorAnd (posLit 742) (negLit 815) (negLit 1328)], true⟩,
     ⟨10, 74, [.and2 (posLit 274) (posLit 1342), .and2 (posLit 1907) (negLit 1406), .xorAnd (posLit 742) (negLit 815) (posLit 1392)], true⟩,
     ⟨74, 6, [], false⟩,
     ⟨6, 19, [], false⟩,
     ⟨19, 0, [.and2 (negLit 1852) (negLit 187), .xorAnd (negLit 721) (negLit 734) (posLit 169)], true⟩]⟩),
   (504349, ⟨56, [negLit 1907, negLit 1903, negLit 1412, negLit 738, posLit 169, posLit 187, posLit 270, posLit 274, posLit 789, posLit 997, posLit 1392, posLit 1393, posLit 1406, posLit 1852],
    [⟨0, 19, [.and2 (negLit 1852) (negLit 187), .xorAnd (negLit 721) (negLit 734) (posLit 169)], true⟩,
     ⟨19, 6, [], false⟩,
     ⟨6, 74, [], false⟩,
     ⟨74, 10, [.and2 (posLit 274) (posLit 1342), .and2 (posLit 1907) (negLit 1406), .xorAnd (posLit 742) (negLit 815) (posLit 1392)], true⟩,
     ⟨10, 81, [.and2 (posLit 274) (posLit 1343), .and2 (posLit 1907) (negLit 1412), .xorAnd (posLit 742) (negLit 815) (posLit 1393)], false⟩,
     ⟨81, 0, [.and2 (posLit 270) (posLit 924), .and2 (posLit 1903) (negLit 997), .xorAnd (posLit 738) (negLit 789) (posLit 966)], true⟩]⟩),
   (505807, ⟨106, [negLit 865, negLit 864, negLit 863, negLit 855, negLit 854, negLit 853, posLit 332, posLit 362, posLit 456, posLit 457, posLit 458, posLit 561, posLit 562, posLit 563, posLit 1141],
    [⟨0, 42, [.and2 (posLit 539) (posLit 332), .xorAnd (negLit 839) (negLit 840) (posLit 362)], false⟩,
     ⟨42, 8, [.and2 (posLit 458) (negLit 1140), .and2 (negLit 563) (negLit 1141), .xorAnd (posLit 855) (posLit 865) (negLit 1144)], true⟩,
     ⟨8, 7, [.lit (posLit 457), .lit (negLit 562), .xor2 (posLit 854) (posLit 864)], true⟩,
     ⟨7, 0, [.lit (posLit 456), .lit (negLit 561), .xor2 (posLit 853) (posLit 863)], true⟩]⟩)]

private theorem valid2 : verifyAllTCuts Q.quickGraphs (cuts2.map Prod.snd) = true := by
  decide +kernel

private def cuts3 : List (Nat × TCutWitness) :=
  [(506345, ⟨54, [negLit 1641, negLit 524, negLit 511, negLit 222, posLit 155, posLit 168, posLit 249, posLit 258, posLit 1688, posLit 1850, posLit 1884, posLit 1893],
    [⟨0, 26, [.and2 (negLit 1850) (negLit 222), .xorAnd (negLit 511) (negLit 524) (posLit 155)], false⟩,
     ⟨26, 13, [.and2 (posLit 258) (negLit 1638), .and2 (posLit 1893) (negLit 1651), .xorAnd (posLit 535) (negLit 614) (negLit 1641)], false⟩,
     ⟨13, 59, [.and2 (posLit 258) (posLit 1655), .and2 (posLit 1893) (negLit 1706), .xorAnd (posLit 535) (negLit 614) (posLit 1688)], false⟩,
     ⟨59, 4, [.and2 (posLit 249) (posLit 640), .and2 (posLit 1884) (negLit 719)], false⟩,
     ⟨4, 17, [.and2 (posLit 249) (negLit 616), .and2 (posLit 1884) (negLit 629)], false⟩,
     ⟨17, 0, [.and2 (negLit 1850) (negLit 168), .xorAnd (negLit 511) (negLit 524) (posLit 146)], true⟩]⟩),
   (506408, ⟨195, [negLit 1826, negLit 1823, negLit 1631, negLit 1630, negLit 1298, negLit 1193, posLit 906, posLit 915, posLit 1213, posLit 1214, posLit 1318, posLit 1319, posLit 1612, posLit 1613, posLit 1633, posLit 1634],
    [⟨1, 15, [.lit (posLit 1214), .lit (negLit 1319), .xor2 (posLit 1631) (posLit 1634)], false⟩,
     ⟨15, 14, [.lit (posLit 1213), .lit (negLit 1318), .xor2 (posLit 1630) (posLit 1633)], false⟩,
     ⟨14, 87, [.and2 (posLit 1213) (negLit 1822), .and2 (negLit 1318) (negLit 1823), .xorAnd (posLit 1630) (posLit 1633) (negLit 1826)], false⟩,
     ⟨87, 7, [.and2 (negLit 1193) (posLit 901), .and2 (posLit 1298) (posLit 906), .xorAnd (negLit 1612) (negLit 1613) (posLit 915)], false⟩,
     ⟨7, 1, [.lit (negLit 1193), .lit (posLit 1298), .xor2 (negLit 1612) (negLit 1613)], true⟩]⟩),
   (506524, ⟨41, [negLit 1890, negLit 1365, negLit 1362, negLit 851, negLit 537, negLit 514, negLit 511, negLit 237, posLit 136, posLit 157, posLit 187, posLit 570, posLit 828, posLit 1338, posLit 1349, posLit 1382, posLit 1406, posLit 1850],
    [⟨0, 27, [.and2 (negLit 828) (posLit 187), .xorAnd (negLit 511) (negLit 514) (posLit 157)], false⟩,
     ⟨27, 15, [.xorAnd (posLit 537) (posLit 570) (negLit 1850)], true⟩,
     ⟨15, 100, [.xorAnd (posLit 537) (posLit 570) (posLit 1890)], true⟩,
     ⟨100, 10, [.and2 (posLit 255) (posLit 1349), .and2 (posLit 867) (posLit 1406), .xorAnd (posLit 532) (posLit 565) (posLit 1382)], false⟩,
     ⟨10, 45, [.and2 (posLit 255) (posLit 1338), .and2 (posLit 867) (negLit 1365), .xorAnd (posLit 532) (posLit 565) (negLit 1362)], false⟩,
     ⟨45, 2, [.and2 (negLit 237) (posLit 427), .and2 (negLit 851) (posLit 460)], false⟩,
     ⟨2, 16, [.and2 (negLit 237) (negLit 406), .and2 (negLit 851) (negLit 409)], false⟩,
     ⟨16, 0, [.and2 (negLit 828) (negLit 136), .xorAnd (negLit 511) (negLit 514) (negLit 133)], true⟩]⟩)]

private theorem valid3 : verifyAllTCuts Q.quickGraphs (cuts3.map Prod.snd) = true := by
  decide +kernel

private def cuts4 : List (Nat × TCutWitness) :=
  [(507462, ⟨130, [negLit 1899, negLit 1898, negLit 1897, negLit 1890, negLit 1889, negLit 1888, negLit 1387, negLit 710, negLit 705, negLit 699, negLit 605, negLit 600, negLit 594, posLit 1176],
    [⟨8, 91, [.and2 (negLit 594) (posLit 1167), .and2 (posLit 699) (posLit 1176), .xorAnd (posLit 1888) (posLit 1897) (negLit 1207)], false⟩,
     ⟨91, 10, [.and2 (negLit 605) (posLit 1378), .and2 (posLit 710) (posLit 1387), .xorAnd (posLit 1890) (posLit 1899) (negLit 1421)], true⟩,
     ⟨10, 9, [.lit (negLit 600), .lit (posLit 705), .xor2 (posLit 1889) (posLit 1898)], true⟩,
     ⟨9, 8, [.lit (negLit 594), .lit (posLit 699), .xor2 (posLit 1888) (posLit 1897)], true⟩]⟩),
   (507463, ⟨54, [negLit 1889, negLit 1888, negLit 1887, negLit 1097, negLit 600, negLit 594, negLit 587, posLit 252, posLit 253, posLit 254, posLit 529, posLit 530, posLit 531, posLit 1312],
    [⟨7, 86, [.and2 (posLit 252) (posLit 1028), .and2 (posLit 1887) (negLit 1097), .xorAnd (posLit 529) (negLit 587) (posLit 1061)], false⟩,
     ⟨86, 9, [.and2 (posLit 254) (posLit 1239), .and2 (posLit 1889) (negLit 1312), .xorAnd (posLit 531) (negLit 600) (posLit 1272)], true⟩,
     ⟨9, 8, [.lit (posLit 253), .lit (posLit 1888), .xor2 (posLit 530) (negLit 594)], true⟩,
     ⟨8, 7, [.lit (posLit 252), .lit (posLit 1887), .xor2 (posLit 529) (negLit 587)], true⟩]⟩),
   (507484, ⟨83, [negLit 1928, negLit 1126, negLit 1125, negLit 1124, negLit 299, negLit 298, negLit 201, negLit 200, posLit 1137, posLit 1138, posLit 1139, posLit 1651, posLit 1736, posLit 1860],
    [⟨13, 106, [.and2 (posLit 200) (posLit 1651), .and2 (negLit 298) (posLit 1664), .xorAnd (posLit 1124) (posLit 1137) (posLit 1736)], false⟩,
     ⟨106, 15, [.and2 (posLit 202) (posLit 1860), .xorAnd (posLit 1126) (posLit 1139) (posLit 1928)], true⟩,
     ⟨15, 14, [.lit (posLit 201), .lit (negLit 299), .xor2 (posLit 1125) (posLit 1138)], false⟩,
     ⟨14, 13, [.lit (posLit 200), .lit (negLit 298), .xor2 (posLit 1124) (posLit 1137)], false⟩]⟩)]

private theorem valid4 : verifyAllTCuts Q.quickGraphs (cuts4.map Prod.snd) = true := by
  decide +kernel

private def cuts5 : List (Nat × TCutWitness) :=
  [(507715, ⟨164, [negLit 1251, negLit 1239, negLit 1238, negLit 1226, negLit 1028, negLit 1015, posLit 228, posLit 229, posLit 321, posLit 923, posLit 1040, posLit 1225, posLit 1250],
    [⟨0, 2, [.lit (posLit 1015), .xor2 (negLit 1225) (negLit 1226)], false⟩,
     ⟨2, 28, [.and2 (negLit 923) (negLit 228), .and2 (posLit 1028) (negLit 229), .xorAnd (negLit 1238) (negLit 1239) (negLit 231)], false⟩,
     ⟨28, 0, [.and2 (posLit 1040) (negLit 319), .xorAnd (negLit 1250) (negLit 1251) (negLit 321)], true⟩]⟩),
   (508195, ⟨54, [negLit 1890, negLit 1889, negLit 1888, negLit 1207, negLit 605, negLit 600, negLit 594, posLit 253, posLit 254, posLit 255, posLit 530, posLit 531, posLit 532, posLit 1421],
    [⟨8, 92, [.and2 (posLit 253) (posLit 1134), .and2 (posLit 1888) (negLit 1207), .xorAnd (posLit 530) (negLit 594) (posLit 1167)], false⟩,
     ⟨92, 10, [.and2 (posLit 255) (posLit 1345), .and2 (posLit 1890) (negLit 1421), .xorAnd (posLit 532) (negLit 605) (posLit 1378)], true⟩,
     ⟨10, 9, [.lit (posLit 254), .lit (posLit 1889), .xor2 (posLit 531) (negLit 600)], true⟩,
     ⟨9, 8, [.lit (posLit 253), .lit (posLit 1888), .xor2 (posLit 530) (negLit 594)], true⟩]⟩),
   (517732, ⟨60, [negLit 1929, negLit 1913, negLit 1301, negLit 1237, negLit 973, negLit 902, negLit 883, posLit 921, posLit 924, posLit 987, posLit 1342, posLit 1343, posLit 1406, posLit 1412],
    [⟨0, 86, [.and2 (negLit 281) (posLit 924), .and2 (negLit 1913) (negLit 997), .xorAnd (posLit 1238) (negLit 1307) (posLit 987)], false⟩,
     ⟨86, 10, [.and2 (posLit 300) (posLit 1343), .and2 (posLit 1929) (negLit 1412)], true⟩,
     ⟨10, 80, [.and2 (posLit 300) (posLit 1342), .and2 (posLit 1929) (negLit 1406)], true⟩,
     ⟨80, 6, [.xorAnd (posLit 1237) (negLit 1301) (posLit 902)], true⟩,
     ⟨6, 77, [.xorAnd (posLit 1237) (negLit 1301) (negLit 883)], false⟩,
     ⟨77, 0, [.and2 (negLit 281) (posLit 921), .and2 (negLit 1913) (negLit 979), .xorAnd (posLit 1238) (negLit 1307) (negLit 973)], false⟩]⟩)]

private theorem valid5 : verifyAllTCuts Q.quickGraphs (cuts5.map Prod.snd) = true := by
  decide +kernel

private def cuts6 : List (Nat × TCutWitness) :=
  [(519094, ⟨72, [negLit 1918, negLit 1506, negLit 1447, negLit 1192, negLit 898, negLit 889, negLit 287, posLit 1132, posLit 1139, posLit 1211, posLit 1926],
    [⟨1, 33, [.xorAnd (negLit 1132) (negLit 1139) (negLit 287)], false⟩,
     ⟨33, 7, [.and2 (negLit 889) (negLit 1027), .and2 (negLit 1918) (negLit 1034)], false⟩,
     ⟨7, 93, [.and2 (negLit 889) (posLit 1087), .and2 (negLit 1918) (negLit 1106)], false⟩,
     ⟨93, 11, [.and2 (posLit 898) (posLit 1506), .and2 (posLit 1926) (negLit 1522), .xorAnd (posLit 1192) (negLit 1211) (negLit 1518)], true⟩,
     ⟨11, 36, [.and2 (posLit 898) (negLit 1447), .and2 (posLit 1926) (negLit 1454), .xorAnd (posLit 1192) (negLit 1211) (negLit 1450)], false⟩,
     ⟨36, 1, [.xorAnd (negLit 1132) (negLit 1139) (posLit 296)], false⟩]⟩),
   (519813, ⟨56, [negLit 1301, negLit 1231, negLit 741, negLit 208, posLit 169, posLit 172, posLit 187, posLit 273, posLit 810, posLit 1852],
    [⟨0, 22, [.and2 (negLit 1852) (negLit 208), .xorAnd (negLit 721) (negLit 734) (posLit 172)], false⟩,
     ⟨22, 9, [.and2 (posLit 273) (negLit 1218), .and2 (posLit 1906) (negLit 1231), .xorAnd (posLit 741) (negLit 810) (negLit 1223)], false⟩,
     ⟨9, 73, [.and2 (posLit 273) (posLit 1237), .and2 (posLit 1906) (negLit 1301), .xorAnd (posLit 741) (negLit 810) (posLit 1287)], false⟩,
     ⟨73, 6, [], false⟩,
     ⟨6, 19, [], false⟩,
     ⟨19, 0, [.and2 (negLit 1852) (negLit 187), .xorAnd (negLit 721) (negLit 734) (posLit 169)], true⟩]⟩),
   (520687, ⟨68, [negLit 1888, negLit 1887, negLit 1886, negLit 1119, negLit 864, negLit 863, negLit 594, negLit 587, negLit 579, negLit 202, posLit 150, posLit 180, posLit 561, posLit 562, posLit 563, posLit 1126],
    [⟨0, 20, [.and2 (negLit 828) (posLit 180), .and2 (negLit 1850) (negLit 202), .xorAnd (negLit 514) (negLit 524) (posLit 150)], false⟩,
     ⟨20, 8, [.and2 (posLit 865) (negLit 1119), .and2 (posLit 1888) (negLit 1126), .xorAnd (posLit 563) (negLit 594) (negLit 1116)], true⟩,
     ⟨8, 7, [.lit (posLit 864), .lit (posLit 1887), .xor2 (posLit 562) (negLit 587)], false⟩,
     ⟨7, 0, [.lit (posLit 863), .lit (posLit 1886), .xor2 (posLit 561) (negLit 579)], false⟩]⟩)]

private theorem valid6 : verifyAllTCuts Q.quickGraphs (cuts6.map Prod.snd) = true := by
  decide +kernel

private def cuts7 : List (Nat × TCutWitness) :=
  [(521897, ⟨147, [negLit 1237, negLit 851, negLit 736, negLit 422, negLit 421, posLit 449, posLit 459, posLit 760, posLit 764, posLit 856, posLit 1270],
    [⟨2, 33, [.and2 (negLit 736) (posLit 273), .xorAnd (negLit 421) (negLit 422) (posLit 243)], false⟩,
     ⟨33, 9, [.and2 (posLit 764) (negLit 1236), .and2 (negLit 856) (negLit 1237), .xorAnd (posLit 449) (posLit 459) (negLit 1233)], false⟩,
     ⟨9, 53, [.and2 (posLit 764) (negLit 1269), .and2 (negLit 856) (negLit 1270), .xorAnd (posLit 449) (posLit 459) (posLit 1257)], true⟩,
     ⟨53, 4, [.and2 (posLit 760) (posLit 554), .and2 (negLit 851) (posLit 564)], false⟩,
     ⟨4, 28, [.and2 (posLit 760) (negLit 526), .and2 (negLit 851) (negLit 527)], false⟩,
     ⟨28, 2, [.and2 (negLit 736) (negLit 250), .xorAnd (negLit 421) (negLit 422) (posLit 237)], false⟩]⟩),
   (522330, ⟨62, [negLit 1529, negLit 1453, negLit 1451, negLit 1348, negLit 1322, negLit 1315, negLit 301, posLit 305, posLit 311, posLit 1427, posLit 1532, posLit 1930, posLit 1933],
    [⟨9, 10, [.lit (negLit 301), .lit (negLit 1930), .xor2 (posLit 1451) (negLit 1529)], false⟩,
     ⟨10, 105, [.and2 (negLit 305) (posLit 1348), .and2 (negLit 1933) (negLit 1427)], false⟩,
     ⟨105, 14, [.and2 (posLit 311) (posLit 1767), .xorAnd (posLit 1453) (negLit 1532) (negLit 1845)], false⟩,
     ⟨14, 102, [.and2 (posLit 311) (posLit 1766), .xorAnd (posLit 1453) (negLit 1532) (negLit 1843)], false⟩,
     ⟨102, 9, [.and2 (negLit 301) (posLit 1243), .and2 (negLit 1930) (negLit 1322), .xorAnd (posLit 1451) (negLit 1529) (posLit 1315)], true⟩]⟩),
   (528543, ⟨56, [negLit 741, negLit 208, posLit 169, posLit 172, posLit 187, posLit 273, posLit 810, posLit 1852, posLit 1906],
    [⟨0, 22, [.and2 (negLit 1852) (negLit 208), .xorAnd (negLit 721) (negLit 734) (posLit 172)], false⟩,
     ⟨22, 9, [.and2 (posLit 273) (negLit 1218), .and2 (posLit 1906) (negLit 1231), .xorAnd (posLit 741) (negLit 810) (negLit 1223)], false⟩,
     ⟨9, 73, [.and2 (posLit 273) (posLit 1237), .and2 (posLit 1906) (negLit 1301), .xorAnd (posLit 741) (negLit 810) (posLit 1287)], false⟩,
     ⟨73, 6, [], false⟩,
     ⟨6, 19, [], false⟩,
     ⟨19, 0, [.and2 (negLit 1852) (negLit 187), .xorAnd (negLit 721) (negLit 734) (posLit 169)], true⟩]⟩)]

private theorem valid7 : verifyAllTCuts Q.quickGraphs (cuts7.map Prod.snd) = true := by
  decide +kernel

private def cuts8 : List (Nat × TCutWitness) :=
  [(530262, ⟨45, [negLit 1888, negLit 1091, negLit 1060, negLit 865, negLit 594, negLit 580, negLit 537, negLit 287, posLit 253, posLit 529, posLit 889, posLit 1129, posLit 1139, posLit 1165, posLit 1196],
    [⟨3, 52, [.and2 (negLit 253) (posLit 529), .and2 (negLit 865) (posLit 562), .xorAnd (posLit 1129) (negLit 1165) (negLit 580)], false⟩,
     ⟨52, 7, [.and2 (negLit 287) (posLit 1024), .and2 (negLit 889) (negLit 1060)], false⟩,
     ⟨7, 91, [.and2 (negLit 287) (posLit 1034), .and2 (negLit 889) (posLit 1091)], true⟩,
     ⟨91, 15, [.xorAnd (posLit 1139) (posLit 1196) (negLit 1918)], false⟩,
     ⟨15, 59, [.xorAnd (posLit 1139) (posLit 1196) (negLit 1888)], false⟩,
     ⟨59, 3, [.and2 (negLit 253) (posLit 537), .and2 (negLit 865) (posLit 570), .xorAnd (posLit 1129) (negLit 1165) (posLit 594)], false⟩]⟩),
   (532493, ⟨90, [negLit 427, negLit 422, negLit 244, posLit 232, posLit 318, posLit 322, posLit 406, posLit 1323, posLit 1342],
    [⟨0, 23, [.and2 (posLit 406) (posLit 140)], false⟩,
     ⟨23, 10, [.and2 (posLit 322) (negLit 1324), .and2 (negLit 427) (negLit 1325), .xorAnd (posLit 232) (posLit 244) (negLit 1323)], true⟩,
     ⟨10, 66, [.and2 (posLit 322) (posLit 1354), .and2 (negLit 427) (posLit 1365), .xorAnd (posLit 232) (posLit 244) (posLit 1342)], false⟩,
     ⟨66, 6, [.and2 (posLit 318) (posLit 846), .and2 (negLit 422) (posLit 857)], false⟩,
     ⟨6, 19, [.and2 (posLit 318) (negLit 826), .and2 (negLit 422) (negLit 827)], false⟩,
     ⟨19, 0, [.and2 (posLit 406) (posLit 136)], false⟩]⟩),
   (534418, ⟨69, [negLit 1874, negLit 665, negLit 654, negLit 524, negLit 514, negLit 146, posLit 148, posLit 157, posLit 644, posLit 655, posLit 829, posLit 841, posLit 852, posLit 1851, posLit 1863],
    [⟨0, 2, [.lit (negLit 841), .lit (negLit 1863), .xor2 (negLit 644) (negLit 654)], true⟩,
     ⟨2, 3, [.lit (negLit 852), .lit (negLit 1874), .xor2 (negLit 655) (negLit 665)], false⟩,
     ⟨3, 17, [.and2 (negLit 862) (negLit 514), .and2 (negLit 1884) (negLit 524)], false⟩,
     ⟨17, 0, [.and2 (negLit 829) (negLit 148), .and2 (negLit 1851) (negLit 157), .xorAnd (negLit 619) (negLit 629) (negLit 146)], false⟩]⟩)]

private theorem valid8 : verifyAllTCuts Q.quickGraphs (cuts8.map Prod.snd) = true := by
  decide +kernel

private def cuts9 : List (Nat × TCutWitness) :=
  [(539889, ⟨106, [negLit 1027, negLit 1024, negLit 865, negLit 864, negLit 855, negLit 854, negLit 514, negLit 422, negLit 409, posLit 150, posLit 180, posLit 252, posLit 457, posLit 458, posLit 562, posLit 563, posLit 827, posLit 828, posLit 1116],
    [⟨0, 19, [.and2 (negLit 409) (posLit 138), .and2 (posLit 514) (posLit 150), .xorAnd (negLit 827) (negLit 828) (posLit 180)], false⟩,
     ⟨19, 8, [.and2 (posLit 458) (negLit 1115), .and2 (negLit 563) (negLit 1116), .xorAnd (posLit 855) (posLit 865) (negLit 1119)], true⟩,
     ⟨8, 7, [.lit (posLit 457), .lit (negLit 562), .xor2 (posLit 854) (posLit 864)], true⟩,
     ⟨7, 31, [.and2 (posLit 457) (negLit 1023), .and2 (negLit 562) (negLit 1024), .xorAnd (posLit 854) (posLit 864) (negLit 1027)], false⟩,
     ⟨31, 2, [.and2 (negLit 422) (posLit 241), .and2 (posLit 527) (posLit 252)], false⟩,
     ⟨2, 0, [.lit (negLit 409), .lit (posLit 514), .xor2 (negLit 827) (negLit 828)], true⟩]⟩),
   (541801, ⟨224, [negLit 1686, negLit 1685, negLit 1530, negLit 1475, negLit 1422, negLit 503, negLit 501, negLit 499, posLit 497, posLit 1370, posLit 1425],
    [⟨3, 55, [.and2 (negLit 1370) (posLit 497), .and2 (posLit 1475) (posLit 501), .xorAnd (negLit 1685) (negLit 1686) (negLit 505)], true⟩,
     ⟨55, 12, [.and2 (negLit 1422) (negLit 1580)], false⟩,
     ⟨12, 103, [.and2 (negLit 1422) (posLit 1635)], false⟩,
     ⟨103, 14, [.and2 (posLit 1425) (posLit 1846), .and2 (negLit 1530) (posLit 1847)], false⟩,
     ⟨14, 56, [.and2 (posLit 1425) (negLit 1790), .and2 (negLit 1530) (negLit 1791)], false⟩,
     ⟨56, 3, [.and2 (negLit 1370) (posLit 499), .and2 (posLit 1475) (posLit 503), .xorAnd (negLit 1685) (negLit 1686) (posLit 508)], false⟩]⟩),
   (548425, ⟨41, [negLit 865, negLit 864, negLit 863, posLit 150, posLit 180, posLit 251, posLit 252, posLit 253, posLit 528, posLit 529, posLit 530, posLit 561, posLit 562, posLit 563, posLit 1119],
    [⟨0, 20, [.and2 (negLit 828) (posLit 180), .xorAnd (negLit 511) (negLit 514) (posLit 150)], false⟩,
     ⟨20, 8, [.and2 (posLit 253) (negLit 1113), .and2 (posLit 865) (negLit 1119), .xorAnd (posLit 530) (posLit 563) (negLit 1116)], true⟩,
     ⟨8, 7, [.lit (posLit 252), .lit (posLit 864), .xor2 (posLit 529) (posLit 562)], true⟩,
     ⟨7, 0, [.lit (posLit 251), .lit (posLit 863), .xor2 (posLit 528) (posLit 561)], true⟩]⟩)]

private theorem valid9 : verifyAllTCuts Q.quickGraphs (cuts9.map Prod.snd) = true := by
  decide +kernel

private def cuts10 : List (Nat × TCutWitness) :=
  [(564922, ⟨64, [negLit 1938, negLit 1932, negLit 312, negLit 303, posLit 314, posLit 1317, posLit 1320, posLit 1661, posLit 1739],
    [⟨9, 102, [.and2 (negLit 303) (posLit 1243), .and2 (negLit 1932) (negLit 1322), .xorAnd (posLit 1661) (negLit 1739) (posLit 1320)], false⟩,
     ⟨102, 14, [.and2 (posLit 314) (posLit 1766)], false⟩,
     ⟨14, 106, [.and2 (posLit 314) (posLit 1769)], false⟩,
     ⟨106, 12, [.and2 (negLit 312) (posLit 1558), .and2 (negLit 1938) (negLit 1637)], false⟩,
     ⟨12, 101, [.and2 (negLit 312) (posLit 1556), .and2 (negLit 1938) (negLit 1634)], false⟩,
     ⟨101, 9, [.and2 (negLit 303) (posLit 1241), .and2 (negLit 1932) (negLit 1319), .xorAnd (posLit 1661) (negLit 1739) (negLit 1317)], true⟩]⟩),
   (568000, ⟨172, [negLit 1312, negLit 1244, negLit 1135, negLit 1034, negLit 1030, negLit 1028, negLit 1027, negLit 898, negLit 892, negLit 296, negLit 290, negLit 288, posLit 294, posLit 1132, posLit 1139, posLit 1240, posLit 1308, posLit 1451, posLit 1506, posLit 1519, posLit 1919, posLit 1924],
    [⟨1, 15, [.lit (posLit 1034), .lit (negLit 1139)], false⟩,
     ⟨15, 95, [.and2 (posLit 1034) (posLit 1919), .and2 (negLit 1139) (posLit 1924)], false⟩,
     ⟨95, 9, [.and2 (posLit 1028) (posLit 1312), .xorAnd (posLit 288) (posLit 294) (posLit 1244)], false⟩,
     ⟨9, 91, [.and2 (posLit 1028) (posLit 1308), .xorAnd (posLit 288) (posLit 294) (posLit 1240)], false⟩,
     ⟨91, 11, [.and2 (posLit 1030) (posLit 1519), .and2 (negLit 1135) (posLit 1523), .xorAnd (posLit 290) (posLit 296) (posLit 1451)], false⟩,
     ⟨11, 80, [.and2 (posLit 1030) (negLit 1506), .and2 (negLit 1135) (negLit 1507), .xorAnd (posLit 290) (posLit 296) (posLit 1447)], true⟩,
     ⟨80, 7, [.and2 (posLit 1027) (posLit 892), .and2 (negLit 1132) (posLit 898)], false⟩,
     ⟨7, 1, [.lit (posLit 1027), .lit (negLit 1132)], false⟩]⟩),
   (585609, ⟨224, [negLit 1712, negLit 1530, negLit 1422, negLit 1397, negLit 823, negLit 820, posLit 1425, posLit 1502, posLit 1713],
    [⟨6, 79, [.and2 (negLit 1397) (posLit 812), .and2 (posLit 1502) (posLit 816), .xorAnd (negLit 1712) (negLit 1713) (negLit 820)], false⟩,
     ⟨79, 12, [.and2 (negLit 1422) (negLit 1607)], false⟩,
     ⟨12, 103, [.and2 (negLit 1422) (posLit 1635)], false⟩,
     ⟨103, 14, [.and2 (posLit 1425) (posLit 1846), .and2 (negLit 1530) (posLit 1847)], false⟩,
     ⟨14, 80, [.and2 (posLit 1425) (negLit 1817), .and2 (negLit 1530) (negLit 1818)], false⟩,
     ⟨80, 6, [.and2 (negLit 1397) (posLit 814), .and2 (posLit 1502) (posLit 818), .xorAnd (negLit 1712) (negLit 1713) (posLit 823)], true⟩]⟩)]

private theorem valid10 : verifyAllTCuts Q.quickGraphs (cuts10.map Prod.snd) = true := by
  decide +kernel

private def cuts11 : List (Nat × TCutWitness) :=
  [(586648, ⟨152, [negLit 1297, negLit 1237, negLit 1236, negLit 903, negLit 902, negLit 741, posLit 805, posLit 806, posLit 1290, posLit 1451],
    [⟨2, 35, [.and2 (negLit 741) (posLit 275), .xorAnd (negLit 1236) (negLit 1237) (posLit 301)], false⟩,
     ⟨35, 11, [.and2 (posLit 806) (negLit 1446), .and2 (negLit 903) (negLit 1447), .xorAnd (posLit 1290) (posLit 1297) (negLit 1451)], true⟩,
     ⟨11, 10, [.lit (posLit 805), .lit (negLit 902)], false⟩,
     ⟨10, 34, [.and2 (posLit 805) (negLit 1341), .and2 (negLit 902) (negLit 1342)], false⟩,
     ⟨34, 2, [.and2 (negLit 741) (posLit 274), .xorAnd (negLit 1236) (negLit 1237) (posLit 300)], false⟩]⟩)]

private theorem valid11 : verifyAllTCuts Q.quickGraphs (cuts11.map Prod.snd) = true := by
  decide +kernel

private def selected : List (Nat × TCutWitness) :=
  cuts0 ++ (cuts1 ++ (cuts2 ++ (cuts3 ++ (cuts4 ++ (cuts5 ++ (cuts6 ++ (cuts7 ++ (cuts8 ++ (cuts9 ++ (cuts10 ++ (cuts11)))))))))))

def tRows : ClauseDB := selected.map fun p => (p.1, p.2.clause)

private theorem verified : verifyAllTCuts graphs (selected.map Prod.snd) = true := by
  rw [← Q.quickGraphs_eq]
  unfold selected verifyAllTCuts
  simp only [List.map_append, List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨valid0, Bool.and_eq_true_iff.mpr ⟨valid1, Bool.and_eq_true_iff.mpr ⟨valid2, Bool.and_eq_true_iff.mpr ⟨valid3, Bool.and_eq_true_iff.mpr ⟨valid4, Bool.and_eq_true_iff.mpr ⟨valid5, Bool.and_eq_true_iff.mpr ⟨valid6, Bool.and_eq_true_iff.mpr ⟨valid7, Bool.and_eq_true_iff.mpr ⟨valid8, Bool.and_eq_true_iff.mpr ⟨valid9, Bool.and_eq_true_iff.mpr ⟨valid10, valid11⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem tri_sat {a : Assign} (h : SatisfiesAllTris a graphs) : dbEval a tRows = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  exact verifyAllTCuts_sound verified a h p.2 (List.mem_map_of_mem hp)

end Db666.ThetaT.LBatch.W
