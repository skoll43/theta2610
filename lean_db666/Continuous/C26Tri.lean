import QTriFast

/-!
# Triangle witnesses for the local proof of the shared proof

The rows retain their one-based input numbers. The kernel checks each
closed walk against the actual parity graphs and proves its odd parity
under the assignment falsifying the corresponding clause.
-/

namespace Db666.ThetaT.LBatch.C26

set_option maxRecDepth 65536
set_option maxHeartbeats 50000000

private def cuts0 : List (Nat × TCutWitness) :=
  [(488264, ⟨271, [negLit 1882, negLit 1881, negLit 1758, negLit 1548, negLit 1443, negLit 503, negLit 432, negLit 431, posLit 504, posLit 1791, posLit 1792],
    [⟨2, 37, [.and2 (negLit 1758) (negLit 313), .xorAnd (negLit 431) (negLit 432) (posLit 246)], false⟩,
     ⟨37, 13, [.and2 (posLit 1792) (negLit 1558), .and2 (negLit 1882) (negLit 1559), .xorAnd (negLit 506) (negLit 507) (negLit 1548)], false⟩,
     ⟨13, 12, [.lit (posLit 1791), .lit (negLit 1881), .xor2 (negLit 503) (negLit 504)], true⟩,
     ⟨12, 36, [.and2 (posLit 1791) (negLit 1453), .and2 (negLit 1881) (negLit 1454), .xorAnd (negLit 503) (negLit 504) (negLit 1443)], false⟩,
     ⟨36, 2, [.and2 (negLit 1758) (negLit 311), .xorAnd (negLit 431) (negLit 432) (posLit 245)], false⟩]⟩),
   (492653, ⟨224, [negLit 1704, negLit 1530, negLit 1422, negLit 1389, posLit 715, posLit 718, posLit 1425, posLit 1494, posLit 1705],
    [⟨5, 73, [.and2 (negLit 1389) (posLit 709), .and2 (posLit 1494) (posLit 713), .xorAnd (negLit 1704) (negLit 1705) (posLit 718)], false⟩,
     ⟨73, 14, [.and2 (posLit 1425) (negLit 1809), .and2 (negLit 1530) (negLit 1810)], false⟩,
     ⟨14, 103, [.and2 (posLit 1425) (posLit 1846), .and2 (negLit 1530) (posLit 1847)], false⟩,
     ⟨103, 12, [.and2 (negLit 1422) (posLit 1635)], false⟩,
     ⟨12, 72, [.and2 (negLit 1422) (negLit 1599)], false⟩,
     ⟨72, 5, [.and2 (negLit 1389) (posLit 707), .and2 (posLit 1494) (posLit 711), .xorAnd (negLit 1704) (negLit 1705) (negLit 715)], true⟩]⟩),
   (498458, ⟨266, [negLit 1860, negLit 1766, negLit 1753, negLit 1739, negLit 1243, negLit 1242, negLit 1230, negLit 1229, posLit 208, posLit 222, posLit 223, posLit 1321, posLit 1322, posLit 1648, posLit 1661],
    [⟨0, 26, [.and2 (negLit 1648) (posLit 222), .and2 (posLit 1753) (posLit 223), .xorAnd (negLit 1229) (negLit 1230) (posLit 208)], false⟩,
     ⟨26, 15, [.and2 (posLit 1739) (negLit 1860), .xorAnd (posLit 1321) (posLit 1322) (negLit 1856)], false⟩,
     ⟨15, 1, [.lit (posLit 1739), .xor2 (posLit 1321) (posLit 1322)], true⟩,
     ⟨1, 2, [.lit (negLit 1661), .lit (posLit 1766), .xor2 (negLit 1242) (negLit 1243)], false⟩,
     ⟨2, 0, [.lit (negLit 1648), .lit (posLit 1753), .xor2 (negLit 1229) (negLit 1230)], false⟩]⟩)]

private theorem valid0 : verifyAllTCuts Q.quickGraphs (cuts0.map Prod.snd) = true := by
  decide +kernel

private def cuts1 : List (Nat × TCutWitness) :=
  [(499639, ⟨143, [negLit 1806, negLit 1161, negLit 1154, negLit 1056, negLit 1049, negLit 796, negLit 769, negLit 698, negLit 691, negLit 664, negLit 481, negLit 448, posLit 447, posLit 1783, posLit 1784, posLit 1814],
    [⟨3, 50, [.and2 (negLit 664) (posLit 436), .and2 (posLit 769) (posLit 447), .xorAnd (negLit 1783) (negLit 1784) (negLit 481)], false⟩,
     ⟨50, 7, [.and2 (negLit 691) (negLit 1048), .and2 (posLit 796) (negLit 1049), .xorAnd (posLit 1806) (posLit 1814) (negLit 1056)], false⟩,
     ⟨7, 8, [.lit (negLit 691), .lit (posLit 796), .xor2 (posLit 1806) (posLit 1814)], false⟩,
     ⟨8, 51, [.and2 (negLit 698) (negLit 1153), .and2 (posLit 803) (negLit 1154), .xorAnd (posLit 1807) (posLit 1815) (negLit 1161)], false⟩,
     ⟨51, 3, [.and2 (negLit 664) (posLit 437), .and2 (posLit 769) (posLit 448), .xorAnd (negLit 1783) (negLit 1784) (negLit 488)], true⟩]⟩),
   (500382, ⟨269, [negLit 1860, negLit 1857, negLit 1334, negLit 212, posLit 213, posLit 221, posLit 222, posLit 1323, posLit 1743, posLit 1754],
    [⟨2, 28, [.and2 (posLit 1743) (negLit 314)], false⟩,
     ⟨28, 14, [.and2 (negLit 1860) (negLit 1664), .xorAnd (negLit 221) (negLit 222) (posLit 1638)], false⟩,
     ⟨14, 105, [.and2 (negLit 1860) (negLit 1741), .xorAnd (negLit 221) (negLit 222) (posLit 1649)], false⟩,
     ⟨105, 11, [.and2 (posLit 1754) (negLit 1425), .and2 (negLit 1857) (negLit 1426), .xorAnd (negLit 212) (negLit 213) (posLit 1334)], true⟩,
     ⟨11, 25, [.and2 (posLit 1754) (negLit 1348), .and2 (negLit 1857) (negLit 1349), .xorAnd (negLit 212) (negLit 213) (posLit 1323)], false⟩,
     ⟨25, 2, [.and2 (posLit 1743) (negLit 308)], false⟩]⟩),
   (502297, ⟨228, [negLit 1650, negLit 1638, negLit 1548, negLit 1547, negLit 1453, negLit 1452, negLit 1443, negLit 1442, negLit 503, negLit 312, negLit 310, negLit 246, negLit 245, negLit 234, negLit 233, posLit 215, posLit 311, posLit 313, posLit 1533, posLit 1558, posLit 1791, posLit 1792],
    [⟨0, 25, [.and2 (negLit 1428) (posLit 215), .and2 (posLit 1533) (posLit 218)], false⟩,
     ⟨25, 13, [.and2 (posLit 1452) (negLit 1650), .xorAnd (posLit 310) (posLit 312) (negLit 1638)], false⟩,
     ⟨13, 14, [.lit (posLit 1452), .xor2 (posLit 310) (posLit 312)], true⟩,
     ⟨14, 48, [.and2 (posLit 1453) (negLit 1791), .and2 (negLit 1558) (negLit 1792), .xorAnd (posLit 311) (posLit 313) (posLit 1758)], false⟩,
     ⟨48, 3, [.and2 (posLit 1443) (posLit 503), .and2 (negLit 1548) (posLit 506), .xorAnd (negLit 245) (negLit 246) (posLit 431)], true⟩,
     ⟨3, 0, [.lit (posLit 1442), .lit (negLit 1547), .xor2 (negLit 233) (negLit 234)], true⟩]⟩)]

private theorem valid1 : verifyAllTCuts Q.quickGraphs (cuts1.map Prod.snd) = true := by
  decide +kernel

private def cuts2 : List (Nat × TCutWitness) :=
  [(503461, ⟨229, [negLit 1686, negLit 1650, negLit 1639, negLit 1565, negLit 1560, negLit 1460, negLit 1455, negLit 502, negLit 470, negLit 215, posLit 937, posLit 1429, posLit 1534, posLit 1665],
    [⟨0, 42, [.and2 (posLit 1460) (negLit 937), .and2 (negLit 1565) (negLit 938)], true⟩,
     ⟨42, 3, [.and2 (posLit 1455) (negLit 470), .and2 (negLit 1560) (negLit 471)], false⟩,
     ⟨3, 47, [.and2 (posLit 1455) (posLit 502), .and2 (negLit 1560) (posLit 505)], true⟩,
     ⟨47, 13, [.and2 (posLit 1464) (negLit 1686), .xorAnd (posLit 397) (posLit 400) (posLit 1665)], false⟩,
     ⟨13, 25, [.and2 (posLit 1464) (negLit 1650), .xorAnd (posLit 397) (posLit 400) (negLit 1639)], false⟩,
     ⟨25, 0, [.and2 (negLit 1429) (posLit 215), .and2 (posLit 1534) (posLit 218)], true⟩]⟩),
   (507280, ⟨223, [negLit 1525, negLit 1523, negLit 1413, negLit 1210, posLit 1206, posLit 1420, posLit 1518, posLit 1833, posLit 1838],
    [⟨8, 96, [.and2 (negLit 1413) (posLit 1101), .and2 (posLit 1518) (posLit 1105)], false⟩,
     ⟨96, 14, [.and2 (posLit 1420) (negLit 1835), .and2 (negLit 1525) (negLit 1836), .xorAnd (posLit 1206) (posLit 1210) (negLit 1833)], true⟩,
     ⟨14, 100, [.and2 (posLit 1420) (negLit 1842), .and2 (negLit 1525) (negLit 1843), .xorAnd (posLit 1206) (posLit 1210) (posLit 1838)], false⟩,
     ⟨100, 10, [.and2 (negLit 1523) (posLit 1315)], false⟩,
     ⟨10, 93, [.and2 (negLit 1523) (negLit 1308)], false⟩,
     ⟨93, 8, [.and2 (negLit 1413) (negLit 1092), .and2 (posLit 1518) (negLit 1093)], false⟩]⟩),
   (508104, ⟨84, [negLit 1529, negLit 1244, negLit 1231, negLit 1227, negLit 301, negLit 300, posLit 203, posLit 204, posLit 208, posLit 1240],
    [⟨10, 100, [.and2 (posLit 203) (posLit 1336), .and2 (negLit 300) (posLit 1349)], false⟩,
     ⟨100, 15, [.and2 (posLit 208) (posLit 1857), .xorAnd (posLit 1231) (posLit 1244) (posLit 1929)], false⟩,
     ⟨15, 103, [.and2 (posLit 208) (posLit 1858), .xorAnd (posLit 1231) (posLit 1244) (posLit 1930)], false⟩,
     ⟨103, 11, [.and2 (posLit 204) (posLit 1441), .and2 (negLit 301) (posLit 1454), .xorAnd (posLit 1227) (posLit 1240) (posLit 1529)], true⟩,
     ⟨11, 10, [.lit (posLit 203), .lit (negLit 300)], false⟩]⟩)]

private theorem valid2 : verifyAllTCuts Q.quickGraphs (cuts2.map Prod.snd) = true := by
  decide +kernel

private def cuts3 : List (Nat × TCutWitness) :=
  [(508833, ⟨158, [negLit 1412, negLit 1330, negLit 1323, negLit 1034, negLit 1029, negLit 924, posLit 282, posLit 289, posLit 929, posLit 1008],
    [⟨0, 28, [.and2 (posLit 1008) (posLit 195)], false⟩,
     ⟨28, 15, [.and2 (posLit 929) (negLit 1853), .and2 (negLit 1034) (negLit 1854)], false⟩,
     ⟨15, 100, [.and2 (posLit 929) (posLit 1914), .and2 (negLit 1034) (posLit 1920)], false⟩,
     ⟨100, 10, [.and2 (posLit 924) (posLit 1412), .and2 (negLit 1029) (posLit 1417), .xorAnd (posLit 282) (posLit 289) (posLit 1349)], true⟩,
     ⟨10, 23, [.and2 (posLit 924) (negLit 1330), .and2 (negLit 1029) (negLit 1331), .xorAnd (posLit 282) (posLit 289) (negLit 1323)], false⟩,
     ⟨23, 0, [.and2 (posLit 1008) (posLit 190)], false⟩]⟩),
   (510689, ⟨269, [negLit 1857, negLit 1853, negLit 1848, negLit 1330, negLit 212, posLit 213, posLit 1323, posLit 1743, posLit 1744, posLit 1750, posLit 1754],
    [⟨0, 88, [.and2 (posLit 1750) (negLit 996), .and2 (negLit 1853) (negLit 997)], false⟩,
     ⟨88, 11, [.and2 (posLit 1754) (negLit 1411), .and2 (negLit 1857) (negLit 1412), .xorAnd (negLit 212) (negLit 213) (posLit 1330)], true⟩,
     ⟨11, 25, [.and2 (posLit 1754) (negLit 1348), .and2 (negLit 1857) (negLit 1349), .xorAnd (negLit 212) (negLit 213) (posLit 1323)], false⟩,
     ⟨25, 2, [.and2 (posLit 1743) (negLit 308)], false⟩,
     ⟨2, 16, [.and2 (posLit 1743) (negLit 236)], false⟩,
     ⟨16, 0, [.and2 (posLit 1744) (negLit 326), .and2 (negLit 1848) (negLit 327)], false⟩]⟩),
   (519065, ⟨227, [negLit 1686, negLit 1675, negLit 1639, negLit 1535, negLit 1430, negLit 502, negLit 215, posLit 141, posLit 142, posLit 218, posLit 400, posLit 1429, posLit 1534, posLit 1640],
    [⟨0, 36, [.and2 (posLit 1429) (posLit 397), .and2 (negLit 1534) (posLit 400)], false⟩,
     ⟨36, 13, [.and2 (posLit 1439) (negLit 1675), .xorAnd (posLit 215) (posLit 218) (posLit 1639)], true⟩,
     ⟨13, 47, [.and2 (posLit 1439) (negLit 1686), .xorAnd (posLit 215) (posLit 218) (posLit 1640)], false⟩,
     ⟨47, 3, [.and2 (posLit 1430) (posLit 502), .and2 (negLit 1535) (posLit 505), .xorAnd (negLit 141) (negLit 142) (posLit 417)], true⟩,
     ⟨3, 0, [.lit (posLit 1429), .lit (negLit 1534)], true⟩]⟩)]

private theorem valid3 : verifyAllTCuts Q.quickGraphs (cuts3.map Prod.snd) = true := by
  decide +kernel

private def cuts4 : List (Nat × TCutWitness) :=
  [(529853, ⟨223, [negLit 1523, negLit 1413, negLit 1345, negLit 1134, negLit 294, negLit 287, posLit 1135, posLit 1450, posLit 1518],
    [⟨2, 33, [.and2 (negLit 1345) (negLit 289), .and2 (posLit 1450) (negLit 290), .xorAnd (negLit 1134) (negLit 1135) (negLit 287)], false⟩,
     ⟨33, 8, [.and2 (negLit 1413) (negLit 1029), .and2 (posLit 1518) (negLit 1030)], false⟩,
     ⟨8, 93, [.and2 (negLit 1413) (negLit 1092), .and2 (posLit 1518) (negLit 1093)], false⟩,
     ⟨93, 10, [.and2 (negLit 1523) (negLit 1308)], false⟩,
     ⟨10, 34, [.and2 (negLit 1523) (negLit 1240)], false⟩,
     ⟨34, 2, [.and2 (negLit 1345) (negLit 300), .and2 (posLit 1450) (negLit 301), .xorAnd (negLit 1134) (negLit 1135) (posLit 294)], true⟩]⟩),
   (543257, ⟨262, [negLit 1637, negLit 1545, negLit 1539, negLit 218, posLit 184, posLit 187, posLit 222, posLit 914, posLit 915, posLit 1721, posLit 1749, posLit 1826],
    [⟨0, 26, [.and2 (negLit 1644) (posLit 222), .and2 (posLit 1749) (posLit 223), .xorAnd (negLit 837) (negLit 838) (posLit 187)], false⟩,
     ⟨26, 15, [.and2 (posLit 1721) (negLit 1860)], false⟩,
     ⟨15, 105, [.and2 (posLit 1721) (negLit 1938)], false⟩,
     ⟨105, 13, [.and2 (negLit 1826) (posLit 1637), .xorAnd (negLit 914) (negLit 915) (posLit 1616)], true⟩,
     ⟨13, 25, [.and2 (negLit 1826) (negLit 1545), .xorAnd (negLit 914) (negLit 915) (negLit 1539)], false⟩,
     ⟨25, 0, [.and2 (negLit 1644) (negLit 218), .and2 (posLit 1749) (negLit 219), .xorAnd (negLit 837) (negLit 838) (posLit 184)], false⟩]⟩),
   (545853, ⟨55, [negLit 1851, negLit 1721, negLit 1651, negLit 1642, negLit 1638, negLit 879, negLit 829, posLit 159, posLit 166, posLit 632, posLit 675, posLit 1657, posLit 1699],
    [⟨0, 26, [.and2 (negLit 1851) (negLit 222), .xorAnd (negLit 616) (negLit 629) (posLit 166)], false⟩,
     ⟨26, 13, [.and2 (posLit 268) (negLit 1638), .and2 (posLit 1902) (negLit 1651), .xorAnd (posLit 640) (negLit 719) (negLit 1642)], false⟩,
     ⟨13, 77, [.and2 (posLit 268) (posLit 1657), .and2 (posLit 1902) (negLit 1721), .xorAnd (posLit 640) (negLit 719) (posLit 1699)], false⟩,
     ⟨77, 6, [.xorAnd (posLit 632) (negLit 675) (posLit 879)], true⟩,
     ⟨6, 19, [.xorAnd (posLit 632) (negLit 675) (negLit 829)], false⟩,
     ⟨19, 0, [.and2 (negLit 1851) (negLit 187), .xorAnd (negLit 616) (negLit 629) (posLit 159)], false⟩]⟩)]

private theorem valid4 : verifyAllTCuts Q.quickGraphs (cuts4.map Prod.snd) = true := by
  decide +kernel

private def cuts5 : List (Nat × TCutWitness) :=
  [(546213, ⟨223, [negLit 1921, negLit 1918, negLit 1523, negLit 1413, posLit 1421, posLit 1518, posLit 1526, posLit 1924, posLit 1930],
    [⟨8, 97, [.and2 (negLit 1413) (posLit 1102), .and2 (posLit 1518) (posLit 1106)], false⟩,
     ⟨97, 15, [.and2 (posLit 1421) (negLit 1920), .and2 (negLit 1526) (negLit 1921), .xorAnd (posLit 1207) (posLit 1211) (negLit 1918)], false⟩,
     ⟨15, 101, [.and2 (posLit 1421) (negLit 1929), .and2 (negLit 1526) (negLit 1930), .xorAnd (posLit 1207) (posLit 1211) (posLit 1924)], true⟩,
     ⟨101, 10, [.and2 (negLit 1523) (posLit 1316)], false⟩,
     ⟨10, 93, [.and2 (negLit 1523) (negLit 1308)], false⟩,
     ⟨93, 8, [.and2 (negLit 1413) (negLit 1092), .and2 (posLit 1518) (negLit 1093)], false⟩]⟩),
   (548096, ⟨222, [negLit 1506, negLit 1449, negLit 1436, negLit 1087, negLit 1086, negLit 1030, negLit 1029, negLit 1017, negLit 1016, negLit 835, negLit 834, negLit 831, negLit 182, negLit 179, posLit 183, posLit 1331, posLit 1344, posLit 1401],
    [⟨0, 20, [.and2 (negLit 1331) (negLit 182), .and2 (posLit 1436) (negLit 183), .xorAnd (negLit 1016) (negLit 1017) (negLit 179)], true⟩,
     ⟨20, 7, [.and2 (negLit 1401) (negLit 834), .and2 (posLit 1506) (negLit 835), .xorAnd (negLit 1086) (negLit 1087) (negLit 831)], false⟩,
     ⟨7, 1, [.lit (negLit 1401), .lit (posLit 1506), .xor2 (negLit 1086) (negLit 1087)], false⟩,
     ⟨1, 2, [.lit (negLit 1344), .lit (posLit 1449), .xor2 (negLit 1029) (negLit 1030)], false⟩,
     ⟨2, 0, [.lit (negLit 1331), .lit (posLit 1436), .xor2 (negLit 1016) (negLit 1017)], false⟩]⟩),
   (549449, ⟨99, [negLit 1686, negLit 1535, negLit 1464, posLit 141, posLit 143, posLit 214, posLit 218, posLit 396, posLit 400, posLit 501, posLit 505, posLit 1429, posLit 1534, posLit 1640],
    [⟨0, 25, [.and2 (posLit 416) (posLit 143), .xorAnd (negLit 1534) (negLit 1535) (posLit 218)], false⟩,
     ⟨25, 13, [.and2 (posLit 400) (negLit 1639), .and2 (negLit 505) (negLit 1640)], true⟩,
     ⟨13, 102, [.and2 (posLit 400) (posLit 1675), .and2 (negLit 505) (posLit 1686)], true⟩,
     ⟨102, 11, [.and2 (negLit 396) (posLit 1464), .and2 (posLit 501) (posLit 1475)], true⟩,
     ⟨11, 24, [.and2 (negLit 396) (negLit 1429), .and2 (posLit 501) (negLit 1430)], true⟩,
     ⟨24, 0, [.and2 (posLit 416) (posLit 141), .xorAnd (negLit 1534) (negLit 1535) (negLit 214)], true⟩]⟩)]

private theorem valid5 : verifyAllTCuts Q.quickGraphs (cuts5.map Prod.snd) = true := by
  decide +kernel

private def cuts6 : List (Nat × TCutWitness) :=
  [(549918, ⟨179, [negLit 1857, negLit 1855, negLit 1854, negLit 1417, negLit 1226, negLit 203, posLit 189, posLit 195, posLit 196, posLit 202, posLit 213, posLit 1312, posLit 1421, posLit 1919, posLit 1924, posLit 1929],
    [⟨0, 26, [.and2 (negLit 1016) (posLit 195), .and2 (posLit 1121) (posLit 202), .xorAnd (negLit 1331) (negLit 1332) (posLit 213)], false⟩,
     ⟨26, 15, [.and2 (posLit 1102) (negLit 1854), .and2 (negLit 1207) (negLit 1855), .xorAnd (posLit 1417) (posLit 1421) (negLit 1857)], false⟩,
     ⟨15, 98, [.and2 (posLit 1102) (posLit 1919), .and2 (negLit 1207) (posLit 1924), .xorAnd (posLit 1417) (posLit 1421) (negLit 1929)], true⟩,
     ⟨98, 9, [.and2 (negLit 1092) (posLit 1312)], false⟩,
     ⟨9, 21, [.and2 (negLit 1092) (negLit 1226)], false⟩,
     ⟨21, 0, [.and2 (negLit 1016) (posLit 189), .and2 (posLit 1121) (posLit 196), .xorAnd (negLit 1331) (negLit 1332) (negLit 203)], false⟩]⟩),
   (550030, ⟨85, [negLit 1349, negLit 1348, negLit 1342, negLit 1336, negLit 1335, negLit 1329, negLit 308, posLit 182, posLit 212, posLit 213, posLit 838, posLit 910],
    [⟨1, 15, [.lit (posLit 213), .xor2 (posLit 1336) (posLit 1349)], false⟩,
     ⟨15, 14, [.lit (posLit 212), .lit (negLit 308), .xor2 (posLit 1335) (posLit 1348)], false⟩,
     ⟨14, 77, [.and2 (posLit 212) (posLit 1749), .and2 (negLit 308) (posLit 1762), .xorAnd (posLit 1335) (posLit 1348) (negLit 1824)], false⟩,
     ⟨77, 6, [.and2 (negLit 182) (posLit 838), .xorAnd (posLit 1329) (posLit 1342) (posLit 910)], false⟩,
     ⟨6, 1, [.lit (negLit 182), .xor2 (posLit 1329) (posLit 1342)], true⟩]⟩),
   (553337, ⟨132, [negLit 1342, negLit 1327, negLit 1323, negLit 742, negLit 616, negLit 265, posLit 274, posLit 632, posLit 721, posLit 1384],
    [⟨0, 22, [.and2 (negLit 616) (posLit 163), .and2 (posLit 721) (posLit 173)], false⟩,
     ⟨22, 10, [.and2 (posLit 637) (negLit 1327), .and2 (negLit 742) (negLit 1328), .xorAnd (posLit 265) (posLit 274) (negLit 1323)], false⟩,
     ⟨10, 65, [.and2 (posLit 637) (posLit 1384), .and2 (negLit 742) (posLit 1392), .xorAnd (posLit 265) (posLit 274) (posLit 1342)], true⟩,
     ⟨65, 6, [.and2 (posLit 632) (posLit 876)], false⟩,
     ⟨6, 18, [.and2 (posLit 632) (negLit 829)], false⟩,
     ⟨18, 0, [.and2 (negLit 616) (posLit 159), .and2 (posLit 721) (posLit 169)], false⟩]⟩)]

private theorem valid6 : verifyAllTCuts Q.quickGraphs (cuts6.map Prod.snd) = true := by
  decide +kernel

private def cuts7 : List (Nat × TCutWitness) :=
  [(553344, ⟨281, [negLit 1859, negLit 1769, negLit 1756, negLit 1616, negLit 1559, negLit 1546, negLit 838, negLit 836, posLit 184, posLit 187, posLit 1545, posLit 1558, posLit 1615, posLit 1826],
    [⟨0, 2, [.lit (negLit 1756), .lit (posLit 1859), .xor2 (negLit 1545) (negLit 1546)], false⟩,
     ⟨2, 1, [.lit (negLit 1769), .xor2 (negLit 1558) (negLit 1559)], true⟩,
     ⟨1, 7, [.lit (negLit 1826), .xor2 (negLit 1615) (negLit 1616)], false⟩,
     ⟨7, 20, [.and2 (negLit 1826) (negLit 838), .xorAnd (negLit 1615) (negLit 1616) (negLit 836)], false⟩,
     ⟨20, 0, [.and2 (negLit 1756) (negLit 186), .and2 (posLit 1859) (negLit 187), .xorAnd (negLit 1545) (negLit 1546) (negLit 184)], false⟩]⟩),
   (563271, ⟨179, [negLit 1408, negLit 1302, negLit 1296, negLit 1191, negLit 1086, negLit 972, negLit 902, negLit 896, negLit 884, negLit 882, posLit 974, posLit 980, posLit 987, posLit 1407],
    [⟨0, 88, [.and2 (posLit 1197) (posLit 980), .xorAnd (negLit 1407) (negLit 1408) (negLit 987)], true⟩,
     ⟨88, 9, [.and2 (negLit 1092) (negLit 1302)], false⟩,
     ⟨9, 83, [.and2 (negLit 1092) (negLit 1296)], false⟩,
     ⟨83, 7, [.and2 (negLit 1086) (posLit 890), .and2 (posLit 1191) (posLit 896), .xorAnd (negLit 1401) (negLit 1402) (negLit 902)], true⟩,
     ⟨7, 82, [.and2 (negLit 1086) (negLit 881), .and2 (posLit 1191) (negLit 882), .xorAnd (negLit 1401) (negLit 1402) (negLit 884)], false⟩,
     ⟨82, 0, [.and2 (posLit 1197) (negLit 972), .xorAnd (negLit 1407) (negLit 1408) (negLit 974)], true⟩]⟩),
   (563284, ⟨144, [negLit 1495, negLit 780, negLit 747, negLit 615, negLit 570, negLit 550, negLit 266, posLit 275, posLit 559, posLit 642, posLit 675, posLit 714, posLit 720, posLit 819, posLit 825, posLit 862, posLit 1445, posLit 1793, posLit 1810, posLit 1900, posLit 1908],
    [⟨1, 6, [.lit (negLit 675)], true⟩,
     ⟨6, 59, [.and2 (negLit 675) (negLit 862)], true⟩,
     ⟨59, 4, [.and2 (posLit 780) (posLit 550), .xorAnd (negLit 1884) (negLit 1885) (negLit 570)], true⟩,
     ⟨4, 68, [.and2 (posLit 780) (posLit 559), .xorAnd (negLit 1884) (negLit 1885) (negLit 615)], false⟩,
     ⟨68, 14, [.and2 (negLit 720) (negLit 1793), .and2 (posLit 825) (negLit 1794)], true⟩,
     ⟨14, 104, [.and2 (negLit 720) (posLit 1810), .and2 (posLit 825) (posLit 1818)], false⟩,
     ⟨104, 11, [.and2 (negLit 714) (posLit 1495), .and2 (posLit 819) (posLit 1503), .xorAnd (posLit 1900) (posLit 1908) (negLit 1532)], true⟩,
     ⟨11, 35, [.and2 (negLit 714) (negLit 1445), .and2 (posLit 819) (negLit 1446), .xorAnd (posLit 1900) (posLit 1908) (negLit 1454)], true⟩,
     ⟨35, 2, [.and2 (negLit 642) (posLit 266), .and2 (posLit 747) (posLit 275)], true⟩,
     ⟨2, 1, [.lit (negLit 642), .lit (posLit 747)], false⟩]⟩)]

private theorem valid7 : verifyAllTCuts Q.quickGraphs (cuts7.map Prod.snd) = true := by
  decide +kernel

private def cuts8 : List (Nat × TCutWitness) :=
  [(573993, ⟨54, [negLit 1850, negLit 1721, negLit 1651, negLit 1641, negLit 870, negLit 828, negLit 570, negLit 527, negLit 524, negLit 511, posLit 258, posLit 1690],
    [⟨0, 26, [.and2 (negLit 1850) (negLit 222), .xorAnd (negLit 511) (negLit 524) (posLit 155)], false⟩,
     ⟨26, 13, [.and2 (posLit 258) (negLit 1638), .and2 (posLit 1893) (negLit 1651), .xorAnd (posLit 535) (negLit 614) (negLit 1641)], false⟩,
     ⟨13, 77, [.and2 (posLit 258) (posLit 1657), .and2 (posLit 1893) (negLit 1721), .xorAnd (posLit 535) (negLit 614) (posLit 1690)], false⟩,
     ⟨77, 6, [.xorAnd (posLit 527) (negLit 570) (posLit 870)], true⟩,
     ⟨6, 19, [.xorAnd (posLit 527) (negLit 570) (negLit 828)], false⟩,
     ⟨19, 0, [.and2 (negLit 1850) (negLit 187), .xorAnd (negLit 511) (negLit 524) (posLit 148)], false⟩]⟩),
   (575253, ⟨65, [negLit 1856, negLit 1223, negLit 833, negLit 810, negLit 747, posLit 181, posLit 208, posLit 721, posLit 728, posLit 1218, posLit 1237, posLit 1244, posLit 1287, posLit 1294],
    [⟨1, 24, [], false⟩,
     ⟨24, 9, [.and2 (posLit 833) (negLit 1237), .and2 (posLit 1856) (negLit 1244), .xorAnd (posLit 181) (negLit 208) (posLit 1218)], false⟩,
     ⟨9, 74, [.and2 (posLit 833) (negLit 1287), .and2 (posLit 1856) (negLit 1294), .xorAnd (posLit 181) (negLit 208) (posLit 1223)], true⟩,
     ⟨74, 5, [.and2 (posLit 1852) (negLit 810), .xorAnd (negLit 169) (negLit 178) (posLit 728)], false⟩,
     ⟨5, 20, [.and2 (posLit 1852) (negLit 747), .xorAnd (negLit 169) (negLit 178) (posLit 721)], false⟩,
     ⟨20, 1, [], false⟩]⟩),
   (580976, ⟨39, [negLit 1406, negLit 1329, negLit 1324, negLit 846, posLit 182, posLit 187, posLit 232, posLit 322, posLit 327, posLit 364, posLit 369],
    [⟨0, 28, [.and2 (negLit 826) (posLit 187)], false⟩,
     ⟨28, 15, [.xorAnd (posLit 327) (posLit 369) (negLit 1848)], false⟩,
     ⟨15, 101, [.xorAnd (posLit 327) (posLit 369) (posLit 1869)], false⟩,
     ⟨101, 10, [.and2 (posLit 232) (posLit 1349), .and2 (posLit 846) (posLit 1406), .xorAnd (posLit 322) (posLit 364) (posLit 1361)], true⟩,
     ⟨10, 23, [.and2 (posLit 232) (negLit 1323), .and2 (posLit 846) (negLit 1329), .xorAnd (posLit 322) (posLit 364) (negLit 1324)], false⟩,
     ⟨23, 0, [.and2 (negLit 826) (posLit 182)], false⟩]⟩)]

private theorem valid8 : verifyAllTCuts Q.quickGraphs (cuts8.map Prod.snd) = true := by
  decide +kernel

private def cuts9 : List (Nat × TCutWitness) :=
  [(581288, ⟨14, [negLit 1013, negLit 943, negLit 942, negLit 571, negLit 516, negLit 513, negLit 147, negLit 146, posLit 149, posLit 551, posLit 1012, posLit 1058],
    [⟨4, 53, [.and2 (negLit 146) (posLit 621), .and2 (negLit 942) (posLit 676)], false⟩,
     ⟨53, 7, [.and2 (negLit 149) (posLit 1012), .xorAnd (posLit 516) (posLit 571) (posLit 1058)], false⟩,
     ⟨7, 62, [.and2 (negLit 149) (posLit 1013), .xorAnd (posLit 516) (posLit 571) (posLit 1059)], true⟩,
     ⟨62, 5, [.and2 (negLit 147) (posLit 726), .and2 (negLit 943) (posLit 781), .xorAnd (posLit 513) (negLit 551) (posLit 772)], false⟩,
     ⟨5, 4, [.lit (negLit 146), .lit (negLit 942)], false⟩]⟩),
   (581379, ⟨158, [negLit 1342, negLit 1323, negLit 1029, negLit 1027, negLit 282, posLit 289, posLit 921, posLit 924, posLit 1008],
    [⟨0, 23, [.and2 (posLit 1008) (posLit 190)], false⟩,
     ⟨23, 10, [.and2 (posLit 924) (negLit 1330), .and2 (negLit 1029) (negLit 1331), .xorAnd (posLit 282) (posLit 289) (negLit 1323)], false⟩,
     ⟨10, 81, [.and2 (posLit 924) (negLit 1400), .and2 (negLit 1029) (negLit 1401), .xorAnd (posLit 282) (posLit 289) (posLit 1342)], true⟩,
     ⟨81, 7, [.and2 (posLit 921) (posLit 884), .and2 (negLit 1027) (posLit 891)], false⟩,
     ⟨7, 20, [.and2 (posLit 921) (negLit 830), .and2 (negLit 1027) (negLit 831)], false⟩,
     ⟨20, 0, [.and2 (posLit 1008) (negLit 179)], false⟩]⟩),
   (591872, ⟨116, [negLit 1887, negLit 1877, negLit 1876, negLit 1850, negLit 587, negLit 579, negLit 524, negLit 482, negLit 474, negLit 419, negLit 149, posLit 195, posLit 1011, posLit 1849, posLit 1886],
    [⟨0, 7, [.lit (negLit 474), .lit (posLit 579), .xor2 (posLit 1876) (posLit 1886)], false⟩,
     ⟨7, 19, [.and2 (negLit 482) (negLit 1010), .and2 (posLit 587) (negLit 1011), .xorAnd (posLit 1877) (posLit 1887) (negLit 1021)], true⟩,
     ⟨19, 0, [.and2 (negLit 419) (posLit 137), .and2 (posLit 524) (posLit 149), .xorAnd (negLit 1849) (negLit 1850) (negLit 195)], false⟩]⟩)]

private theorem valid9 : verifyAllTCuts Q.quickGraphs (cuts9.map Prod.snd) = true := by
  decide +kernel

private def cuts10 : List (Nat × TCutWitness) :=
  [(596056, ⟨102, [negLit 1883, negLit 1882, negLit 1881, negLit 1872, negLit 1871, negLit 1870, negLit 1848, negLit 1441, negLit 1430, negLit 509, negLit 507, negLit 504, negLit 399, negLit 217, posLit 141, posLit 144, posLit 223, posLit 402, posLit 404, posLit 405, posLit 510, posLit 1744, posLit 1849],
    [⟨0, 24, [.and2 (posLit 419) (posLit 141), .xorAnd (negLit 1848) (negLit 1849) (negLit 217)], false⟩,
     ⟨24, 11, [.and2 (negLit 399) (negLit 1429), .and2 (posLit 504) (negLit 1430), .xorAnd (posLit 1870) (posLit 1881) (negLit 1441)], false⟩,
     ⟨11, 12, [.lit (negLit 399), .lit (posLit 504), .xor2 (posLit 1870) (posLit 1881)], true⟩,
     ⟨12, 13, [.lit (negLit 402), .lit (posLit 507), .xor2 (posLit 1871) (posLit 1882)], false⟩,
     ⟨13, 14, [.lit (negLit 404), .lit (posLit 509), .xor2 (posLit 1872) (posLit 1883)], false⟩,
     ⟨14, 27, [.and2 (negLit 405) (negLit 1744), .and2 (posLit 510) (negLit 1745)], true⟩,
     ⟨27, 0, [.and2 (posLit 419) (posLit 144), .xorAnd (negLit 1848) (negLit 1849) (negLit 223)], true⟩]⟩),
   (602685, ⟨208, [negLit 1413, negLit 1302, negLit 1296, negLit 1085, negLit 897, negLit 889, negLit 884, negLit 881, posLit 1086, posLit 1407],
    [⟨0, 88, [.and2 (negLit 1302) (negLit 980), .and2 (posLit 1407) (negLit 981)], false⟩,
     ⟨88, 9, [.and2 (negLit 1413) (negLit 1197)], false⟩,
     ⟨9, 83, [.and2 (negLit 1413) (negLit 1191)], false⟩,
     ⟨83, 7, [.and2 (negLit 1296) (negLit 896), .and2 (posLit 1401) (negLit 897), .xorAnd (negLit 1085) (negLit 1086) (posLit 889)], true⟩,
     ⟨7, 82, [.and2 (negLit 1296) (negLit 883), .and2 (posLit 1401) (negLit 884), .xorAnd (negLit 1085) (negLit 1086) (negLit 881)], false⟩,
     ⟨82, 0, [.and2 (negLit 1302) (negLit 973), .and2 (posLit 1407) (negLit 974)], false⟩]⟩),
   (602886, ⟨101, [negLit 1535, negLit 1440, negLit 1430, negLit 503, negLit 401, negLit 398, negLit 219, negLit 216, posLit 141, posLit 142, posLit 1780, posLit 1781, posLit 1791, posLit 1792],
    [⟨0, 25, [.and2 (posLit 418) (posLit 142), .xorAnd (negLit 1744) (negLit 1745) (negLit 219)], false⟩,
     ⟨25, 12, [.and2 (negLit 401) (negLit 1534), .and2 (posLit 506) (negLit 1535), .xorAnd (posLit 1781) (posLit 1792) (negLit 1545)], false⟩,
     ⟨12, 11, [.lit (negLit 398), .lit (posLit 503), .xor2 (posLit 1780) (posLit 1791)], true⟩,
     ⟨11, 24, [.and2 (negLit 398) (negLit 1429), .and2 (posLit 503) (negLit 1430), .xorAnd (posLit 1780) (posLit 1791) (negLit 1440)], false⟩,
     ⟨24, 0, [.and2 (posLit 418) (posLit 141), .xorAnd (negLit 1744) (negLit 1745) (negLit 216)], false⟩]⟩)]

private theorem valid10 : verifyAllTCuts Q.quickGraphs (cuts10.map Prod.snd) = true := by
  decide +kernel

private def selected : List (Nat × TCutWitness) :=
  cuts0 ++ (cuts1 ++ (cuts2 ++ (cuts3 ++ (cuts4 ++ (cuts5 ++ (cuts6 ++ (cuts7 ++ (cuts8 ++ (cuts9 ++ (cuts10))))))))))

def tRows : ClauseDB := selected.map fun p => (p.1, p.2.clause)

private theorem verified : verifyAllTCuts graphs (selected.map Prod.snd) = true := by
  rw [← Q.quickGraphs_eq]
  unfold selected verifyAllTCuts
  simp only [List.map_append, List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨valid0, Bool.and_eq_true_iff.mpr ⟨valid1, Bool.and_eq_true_iff.mpr ⟨valid2, Bool.and_eq_true_iff.mpr ⟨valid3, Bool.and_eq_true_iff.mpr ⟨valid4, Bool.and_eq_true_iff.mpr ⟨valid5, Bool.and_eq_true_iff.mpr ⟨valid6, Bool.and_eq_true_iff.mpr ⟨valid7, Bool.and_eq_true_iff.mpr ⟨valid8, Bool.and_eq_true_iff.mpr ⟨valid9, valid10⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem tri_sat {a : Assign} (h : SatisfiesAllTris a graphs) : dbEval a tRows = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  exact verifyAllTCuts_sound verified a h p.2 (List.mem_map_of_mem hp)

end Db666.ThetaT.LBatch.C26
