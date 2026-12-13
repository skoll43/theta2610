import LClawCheck

/-! Expressions for every auxiliary read by the K₁,₃ subcertificates. -/

namespace Db666.ThetaT.LBatch.C26.ClawTable

open K13 Claw

set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

private def part0 (v : Nat) : E :=
  if v < 63636 then
    (if v < 63623 then
    (if v < 63604 then
    (if v < 63602 then
    (if v < 63600 then (.xor (.input ⟨228,false⟩) (.input ⟨15,true⟩)) else (.xor (.input ⟨515,true⟩) (.input ⟨540,true⟩))) else
    (if v < 63603 then (.xor (.input ⟨512,true⟩) (.input ⟨29,false⟩)) else (.xor (.input ⟨515,false⟩) (.input ⟨512,false⟩)))) else
    (if v < 63606 then
    (if v < 63605 then (.xor (.input ⟨540,false⟩) (.input ⟨57,true⟩)) else (.xor (.input ⟨540,false⟩) (.input ⟨29,false⟩))) else
    (if v < 63621 then (.xor (.input ⟨617,true⟩) (.input ⟨645,false⟩)) else
    (if v < 63622 then (.xor (.input ⟨725,false⟩) (.input ⟨722,false⟩)) else (.xor (.input ⟨750,false⟩) (.input ⟨78,true⟩)))))) else
    (if v < 63628 then
    (if v < 63625 then
    (if v < 63624 then (.xor (.input ⟨750,false⟩) (.input ⟨31,false⟩)) else (.xor (.input ⟨826,true⟩) (.input ⟨842,false⟩))) else
    (if v < 63627 then (.xor (.input ⟨830,true⟩) (.input ⟨5,false⟩)) else (.xor (.input ⟨830,true⟩) (.input ⟨842,true⟩)))) else
    (if v < 63631 then
    (if v < 63630 then (.xor (.input ⟨826,true⟩) (.input ⟨5,false⟩)) else (.xor (.input ⟨830,false⟩) (.input ⟨826,false⟩))) else
    (if v < 63634 then (.xor (.input ⟨842,false⟩) (.input ⟨88,true⟩)) else
    (if v < 63635 then (.xor (.input ⟨1009,true⟩) (.input ⟨33,false⟩)) else (.xor (.input ⟨1114,true⟩) (.input ⟨1145,false⟩))))))) else
    (if v < 63651 then
    (if v < 63644 then
    (if v < 63642 then
    (if v < 63641 then (.xor (.input ⟨1120,true⟩) (.input ⟨7,false⟩)) else (.xor (.input ⟨1120,false⟩) (.input ⟨1114,false⟩))) else
    (if v < 63643 then (.xor (.input ⟨1145,false⟩) (.input ⟨97,false⟩)) else (.xor (.input ⟨1145,false⟩) (.input ⟨34,false⟩)))) else
    (if v < 63647 then
    (if v < 63645 then (.xor (.input ⟨1219,true⟩) (.input ⟨1250,false⟩)) else (.xor (.input ⟨1225,true⟩) (.input ⟨8,false⟩))) else
    (if v < 63649 then (.xor (.input ⟨1225,true⟩) (.input ⟨1250,true⟩)) else
    (if v < 63650 then (.xor (.input ⟨1219,true⟩) (.input ⟨35,false⟩)) else (.xor (.input ⟨1225,false⟩) (.input ⟨1219,false⟩)))))) else
    (if v < 63656 then
    (if v < 63653 then
    (if v < 63652 then (.xor (.input ⟨1250,false⟩) (.input ⟨98,false⟩)) else (.xor (.input ⟨1250,false⟩) (.input ⟨35,false⟩))) else
    (if v < 63654 then (.xor (.input ⟨1324,true⟩) (.input ⟨1355,false⟩)) else
    (if v < 63655 then (.xor (.input ⟨1330,true⟩) (.input ⟨9,false⟩)) else (.xor (.input ⟨1330,true⟩) (.input ⟨99,false⟩))))) else
    (if v < 63658 then
    (if v < 63657 then (.xor (.input ⟨1330,true⟩) (.input ⟨1355,true⟩)) else (.xor (.input ⟨1324,true⟩) (.input ⟨9,false⟩))) else
    (if v < 63659 then (.xor (.input ⟨1324,true⟩) (.input ⟨36,false⟩)) else
    (if v < 63662 then (.xor (.input ⟨1330,false⟩) (.input ⟨1324,false⟩)) else (.xor (.input ⟨1429,true⟩) (.input ⟨1460,false⟩)))))))

private def part1 (v : Nat) : E :=
  if v < 63702 then
    (if v < 63678 then
    (if v < 63671 then
    (if v < 63668 then
    (if v < 63664 then (.xor (.input ⟨1435,true⟩) (.input ⟨10,false⟩)) else (.xor (.input ⟨1435,true⟩) (.input ⟨100,false⟩))) else
    (if v < 63669 then (.xor (.input ⟨1435,false⟩) (.input ⟨1429,false⟩)) else (.xor (.input ⟨1460,false⟩) (.input ⟨100,false⟩)))) else
    (if v < 63674 then
    (if v < 63672 then (.xor (.input ⟨1534,true⟩) (.input ⟨1565,false⟩)) else (.xor (.input ⟨1540,true⟩) (.input ⟨11,false⟩))) else
    (if v < 63675 then (.xor (.input ⟨1540,true⟩) (.input ⟨1565,true⟩)) else
    (if v < 63677 then (.xor (.input ⟨1534,true⟩) (.input ⟨11,false⟩)) else (.xor (.input ⟨1540,false⟩) (.input ⟨1534,false⟩)))))) else
    (if v < 63689 then
    (if v < 63680 then
    (if v < 63679 then (.xor (.input ⟨1565,false⟩) (.input ⟨101,false⟩)) else (.xor (.input ⟨1565,false⟩) (.input ⟨38,false⟩))) else
    (if v < 63681 then (.xor (.input ⟨1639,true⟩) (.input ⟨1670,false⟩)) else (.xor (.input ⟨1645,true⟩) (.input ⟨12,false⟩)))) else
    (if v < 63696 then
    (if v < 63695 then (.xor (.input ⟨1744,true⟩) (.input ⟨1775,false⟩)) else (.xor (.input ⟨1750,false⟩) (.input ⟨1744,false⟩))) else
    (if v < 63697 then (.xor (.input ⟨1775,false⟩) (.input ⟨103,false⟩)) else
    (if v < 63701 then (.xor (.input ⟨1775,false⟩) (.input ⟨40,false⟩)) else (.xor (.input ⟨1853,true⟩) (.input ⟨1865,true⟩))))))) else
    (if v < 63956 then
    (if v < 63785 then
    (if v < 63774 then
    (if v < 63704 then (.xor (.input ⟨1848,true⟩) (.input ⟨14,false⟩)) else (.xor (.input ⟨1853,false⟩) (.input ⟨1848,false⟩))) else
    (if v < 63775 then (.xor (.input ⟨279,true⟩) (.input ⟨229,true⟩)) else (.xor (.input ⟨1008,true⟩) (.input ⟨1022,false⟩)))) else
    (if v < 63820 then
    (if v < 63814 then (.xor (.input ⟨280,true⟩) (.input ⟨230,true⟩)) else (.xor (.input ⟨1238,false⟩) (.input ⟨1232,false⟩))) else
    (if v < 63911 then (.xor (.input ⟨1323,true⟩) (.input ⟨1343,false⟩)) else
    (if v < 63912 then (.bank (.input ⟨45,true⟩) (.input ⟨20,true⟩) (.input ⟨917,false⟩)) else (.conj (.input ⟨240,true⟩) (.input ⟨423,true⟩)))))) else
    (if v < 64293 then
    (if v < 63958 then
    (if v < 63957 then (.bank (.xor (.input ⟨1250,false⟩) (.input ⟨98,false⟩)) (.input ⟨20,true⟩) (.input ⟨923,false⟩)) else (.conj (.input ⟨281,false⟩) (.xor (.input ⟨1238,false⟩) (.input ⟨1232,false⟩)))) else
    (if v < 64186 then (.xor (.input ⟨1250,false⟩) (.input ⟨23,true⟩)) else
    (if v < 64276 then (.xor (.input ⟨1220,true⟩) (.input ⟨1245,true⟩)) else (.xor (.input ⟨1786,false⟩) (.input ⟨1770,true⟩))))) else
    (if v < 64435 then
    (if v < 64434 then (.xor (.input ⟨1876,false⟩) (.input ⟨1861,true⟩)) else (.conj (.input ⟨468,false⟩) (.xor (.input ⟨1220,true⟩) (.input ⟨1245,true⟩)))) else
    (if v < 64504 then (.xor (.input ⟨1219,true⟩) (.input ⟨48,true⟩)) else
    (if v < 64617 then (.xor (.input ⟨771,false⟩) (.input ⟨749,true⟩)) else (.xor (.input ⟨1586,false⟩) (.input ⟨1561,true⟩)))))))

private def part2 (v : Nat) : E :=
  if v < 64964 then
    (if v < 64882 then
    (if v < 64843 then
    (if v < 64841 then
    (if v < 64833 then (.xor (.input ⟨1796,false⟩) (.input ⟨1771,true⟩)) else (.xor (.input ⟨551,false⟩) (.input ⟨538,true⟩))) else
    (if v < 64842 then (.bank (.xor (.input ⟨540,false⟩) (.input ⟨57,true⟩)) (.xor (.input ⟨750,false⟩) (.input ⟨78,true⟩)) (.input ⟨943,true⟩)) else (.bank (.neg (.xor (.input ⟨750,false⟩) (.input ⟨31,false⟩))) (.neg (.xor (.input ⟨540,false⟩) (.input ⟨29,false⟩))) (.input ⟨329,false⟩)))) else
    (if v < 64879 then
    (if v < 64845 then (.conj (.xor (.input ⟨551,false⟩) (.input ⟨538,true⟩)) (.xor (.input ⟨771,false⟩) (.input ⟨749,true⟩))) else (.xor (.neg (.xor (.input ⟨540,false⟩) (.input ⟨750,false⟩))) (.input ⟨55,true⟩))) else
    (if v < 64880 then (.bank (.xor (.input ⟨540,false⟩) (.input ⟨57,true⟩)) (.xor (.input ⟨1145,false⟩) (.input ⟨97,false⟩)) (.input ⟨945,true⟩)) else
    (if v < 64881 then (.bank (.neg (.xor (.input ⟨1145,false⟩) (.input ⟨34,false⟩))) (.neg (.xor (.input ⟨540,false⟩) (.input ⟨29,false⟩))) (.input ⟨332,false⟩)) else (.conj (.xor (.input ⟨572,true⟩) (.input ⟨542,true⟩)) (.xor (.input ⟨1166,false⟩) (.input ⟨1141,true⟩))))))) else
    (if v < 64936 then
    (if v < 64927 then
    (if v < 64883 then (.xor (.input ⟨540,false⟩) (.input ⟨1145,false⟩)) else (.xor (.neg (.xor (.input ⟨540,false⟩) (.input ⟨1145,false⟩))) (.input ⟨59,true⟩))) else
    (if v < 64935 then (.xor (.input ⟨576,true⟩) (.input ⟨546,true⟩)) else (.bank (.xor (.input ⟨540,false⟩) (.input ⟨57,true⟩)) (.xor (.input ⟨1565,false⟩) (.input ⟨101,false⟩)) (.input ⟨949,true⟩)))) else
    (if v < 64939 then
    (if v < 64937 then (.bank (.neg (.xor (.input ⟨1565,false⟩) (.input ⟨38,false⟩))) (.neg (.xor (.input ⟨540,false⟩) (.input ⟨29,false⟩))) (.input ⟨336,false⟩)) else (.conj (.xor (.input ⟨576,true⟩) (.input ⟨546,true⟩)) (.xor (.input ⟨1586,false⟩) (.input ⟨1561,true⟩)))) else
    (if v < 64955 then (.xor (.neg (.xor (.input ⟨540,false⟩) (.input ⟨1565,false⟩))) (.input ⟨63,true⟩)) else
    (if v < 64963 then (.xor (.input ⟨578,true⟩) (.input ⟨548,true⟩)) else (.bank (.xor (.input ⟨540,false⟩) (.input ⟨57,true⟩)) (.xor (.input ⟨1775,false⟩) (.input ⟨103,false⟩)) (.input ⟨951,true⟩))))))) else
    (if v < 65878 then
    (if v < 65467 then
    (if v < 64967 then
    (if v < 64965 then (.bank (.neg (.xor (.input ⟨1775,false⟩) (.input ⟨40,false⟩))) (.neg (.xor (.input ⟨540,false⟩) (.input ⟨29,false⟩))) (.input ⟨338,false⟩)) else (.conj (.xor (.input ⟨578,true⟩) (.input ⟨548,true⟩)) (.xor (.input ⟨1796,false⟩) (.input ⟨1771,true⟩)))) else
    (if v < 65016 then (.xor (.neg (.xor (.input ⟨540,false⟩) (.input ⟨1775,false⟩))) (.input ⟨65,true⟩)) else (.xor (.input ⟨622,true⟩) (.input ⟨677,true⟩)))) else
    (if v < 65494 then
    (if v < 65484 then (.xor (.input ⟨1223,true⟩) (.input ⟨1288,false⟩)) else (.xor (.input ⟨1328,true⟩) (.input ⟨1393,false⟩))) else
    (if v < 65501 then (.xor (.input ⟨1393,false⟩) (.input ⟨1353,true⟩)) else
    (if v < 65511 then (.xor (.input ⟨1433,true⟩) (.input ⟨1498,false⟩)) else (.xor (.input ⟨1498,false⟩) (.input ⟨1458,true⟩)))))) else
    (if v < 65891 then
    (if v < 65885 then
    (if v < 65884 then (.xor (.input ⟨1295,false⟩) (.input ⟨1249,true⟩)) else (.xor (.input ⟨834,true⟩) (.input ⟨884,true⟩))) else
    (if v < 65889 then (.xor (.input ⟨1329,true⟩) (.input ⟨1400,false⟩)) else
    (if v < 65890 then (.bank (.xor (.input ⟨830,true⟩) (.input ⟨5,false⟩)) (.xor (.input ⟨1324,true⟩) (.input ⟨9,false⟩)) (.input ⟨182,true⟩)) else (.xor (.input ⟨1329,true⟩) (.input ⟨1354,true⟩))))) else
    (if v < 65895 then
    (if v < 65893 then (.conj (.xor (.input ⟨834,true⟩) (.input ⟨884,true⟩)) (.xor (.input ⟨1329,true⟩) (.input ⟨1354,true⟩))) else (.xor (.neg (.xor (.input ⟨830,true⟩) (.input ⟨1324,true⟩))) (.input ⟨92,true⟩))) else
    (if v < 66202 then (.xor (.input ⟨1400,false⟩) (.input ⟨1354,true⟩)) else
    (if v < 66304 then (.xor (.input ⟨1015,true⟩) (.input ⟨1040,true⟩)) else (.xor (.input ⟨1021,true⟩) (.input ⟨1046,true⟩)))))))

private def part3 (v : Nat) : E :=
  if v < 68141 then
    (if v < 67518 then
    (if v < 67006 then
    (if v < 66942 then
    (if v < 66725 then (.xor (.input ⟨1437,true⟩) (.input ⟨1513,true⟩)) else (.xor (.input ⟨1438,true⟩) (.input ⟨1514,true⟩))) else
    (if v < 66996 then (.xor (.input ⟨1307,true⟩) (.input ⟨1256,true⟩)) else (.xor (.input ⟨1754,true⟩) (.input ⟨1830,true⟩)))) else
    (if v < 67332 then
    (if v < 67074 then (.xor (.input ⟨1830,true⟩) (.input ⟨1779,true⟩)) else (.xor (.input ⟨1336,true⟩) (.input ⟨1361,true⟩))) else
    (if v < 67516 then (.bank (.xor (.input ⟨1534,true⟩) (.input ⟨11,false⟩)) (.xor (.input ⟨1645,true⟩) (.input ⟨12,false⟩)) (.input ⟨218,true⟩)) else
    (if v < 67517 then (.side false 1 1 2 9) else (.xor (.input ⟨228,false⟩) (.input ⟨21,true⟩)))))) else
    (if v < 67696 then
    (if v < 67521 then
    (if v < 67519 then (.bank (.neg (.input ⟨33,false⟩)) (.neg (.xor (.input ⟨228,false⟩) (.input ⟨15,true⟩))) (.input ⟨319,false⟩)) else (.conj (.xor (.input ⟨279,true⟩) (.input ⟨229,true⟩)) (.input ⟨1022,false⟩))) else
    (if v < 67522 then (.xor (.input ⟨228,false⟩) (.input ⟨22,true⟩)) else
    (if v < 67692 then (.conj (.xor (.input ⟨280,true⟩) (.input ⟨230,true⟩)) (.input ⟨1113,false⟩)) else (.side false 1 0 1 14)))) else
    (if v < 68122 then
    (if v < 68121 then (.conj (.input ⟨284,false⟩) (.input ⟨1547,false⟩)) else (.side false 3 1 2 9)) else
    (if v < 68127 then (.conj (.input ⟨466,false⟩) (.input ⟨1035,true⟩)) else
    (if v < 68137 then (.conj (.input ⟨467,false⟩) (.input ⟨1140,false⟩)) else (.side false 3 1 2 11)))))) else
    (if v < 68677 then
    (if v < 68163 then
    (if v < 68155 then
    (if v < 68145 then (.conj (.input ⟨468,false⟩) (.input ⟨1245,true⟩)) else (.conj (.input ⟨469,false⟩) (.input ⟨1350,false⟩))) else
    (if v < 68156 then (.side false 3 1 2 13) else (.conj (.input ⟨470,false⟩) (.input ⟨1430,true⟩)))) else
    (if v < 68511 then
    (if v < 68508 then (.conj (.input ⟨471,false⟩) (.input ⟨1560,false⟩)) else (.side false 4 1 2 6)) else
    (if v < 68512 then (.xor (.input ⟨540,false⟩) (.input ⟨55,true⟩)) else
    (if v < 68672 then (.conj (.xor (.input ⟨551,false⟩) (.input ⟨538,true⟩)) (.input ⟨724,false⟩)) else (.side false 5 0 1 9))))) else
    (if v < 69902 then
    (if v < 69800 then
    (if v < 68682 then (.xor (.input ⟨620,true⟩) (.input ⟨70,true⟩)) else (.conj (.xor (.input ⟨622,true⟩) (.input ⟨677,true⟩)) (.input ⟨1142,false⟩))) else
    (if v < 69801 then (.side false 7 1 2 7) else
    (if v < 69901 then (.bank (.xor (.input ⟨842,false⟩) (.input ⟨88,true⟩)) (.neg (.input ⟨78,true⟩)) (.input ⟨963,false⟩)) else (.side false 9 0 2 1)))) else
    (if v < 69904 then
    (if v < 69903 then (.xor (.input ⟨1009,true⟩) (.input ⟨21,false⟩)) else (.bank (.neg (.input ⟨15,true⟩)) (.neg (.xor (.input ⟨1009,true⟩) (.input ⟨33,false⟩))) (.input ⟨319,true⟩))) else
    (if v < 69912 then (.conj (.xor (.input ⟨1008,true⟩) (.input ⟨1022,false⟩)) (.input ⟨229,true⟩)) else
    (if v < 69916 then (.xor (.input ⟨1009,true⟩) (.input ⟨111,true⟩)) else (.bank (.neg (.input ⟨41,false⟩)) (.neg (.xor (.input ⟨1009,true⟩) (.input ⟨33,false⟩))) (.input ⟨377,false⟩)))))))

private def part4 (v : Nat) : E :=
  if v < 71016 then
    (if v < 70757 then
    (if v < 69973 then
    (if v < 69970 then
    (if v < 69968 then (.conj (.xor (.input ⟨1021,true⟩) (.input ⟨1046,true⟩)) (.input ⟨1866,true⟩)) else (.side false 9 0 2 9)) else
    (if v < 69971 then (.bank (.input ⟨34,false⟩) (.neg (.xor (.input ⟨1009,true⟩) (.input ⟨33,false⟩))) (.input ⟨370,false⟩)) else (.side false 9 0 2 10))) else
    (if v < 69977 then
    (if v < 69974 then (.bank (.neg (.input ⟨34,false⟩)) (.neg (.xor (.input ⟨1009,true⟩) (.input ⟨33,false⟩))) (.input ⟨370,false⟩)) else (.xor (.input ⟨1009,true⟩) (.input ⟨105,true⟩))) else
    (if v < 70342 then (.conj (.xor (.input ⟨1015,true⟩) (.input ⟨1040,true⟩)) (.input ⟨1302,false⟩)) else
    (if v < 70343 then (.side false 10 0 1 9) else (.bank (.xor (.input ⟨1120,true⟩) (.input ⟨7,false⟩)) (.neg (.input ⟨6,false⟩)) (.input ⟨188,false⟩)))))) else
    (if v < 70999 then
    (if v < 70765 then
    (if v < 70764 then (.side false 11 0 1 6) else (.xor (.input ⟨1225,true⟩) (.input ⟨81,false⟩))) else
    (if v < 70766 then (.bank (.xor (.input ⟨1225,true⟩) (.input ⟨8,false⟩)) (.input ⟨4,false⟩) (.input ⟨172,false⟩)) else (.conj (.xor (.input ⟨1223,true⟩) (.input ⟨1288,false⟩)) (.input ⟨728,false⟩)))) else
    (if v < 71006 then
    (if v < 71005 then (.side false 11 1 2 1) else (.xor (.input ⟨1250,false⟩) (.input ⟨91,false⟩))) else
    (if v < 71011 then (.conj (.xor (.input ⟨1295,false⟩) (.input ⟨1249,true⟩)) (.input ⟨833,true⟩)) else
    (if v < 71015 then (.xor (.input ⟨1250,false⟩) (.input ⟨122,true⟩)) else (.bank (.neg (.input ⟨41,false⟩)) (.neg (.xor (.input ⟨1250,false⟩) (.input ⟨35,false⟩))) (.input ⟨390,false⟩))))))) else
    (if v < 71142 then
    (if v < 71078 then
    (if v < 71075 then
    (if v < 71074 then (.conj (.xor (.input ⟨1307,true⟩) (.input ⟨1256,true⟩)) (.input ⟨1868,true⟩)) else (.side false 11 1 2 10)) else
    (if v < 71077 then (.bank (.xor (.input ⟨1250,false⟩) (.input ⟨98,false⟩)) (.neg (.input ⟨97,false⟩)) (.input ⟨980,false⟩)) else (.side false 11 1 2 11))) else
    (if v < 71135 then
    (if v < 71128 then (.bank (.xor (.input ⟨1250,false⟩) (.input ⟨98,false⟩)) (.input ⟨99,false⟩) (.input ⟨987,true⟩)) else (.side false 11 1 2 16)) else
    (if v < 71136 then (.xor (.input ⟨1250,false⟩) (.input ⟨122,true⟩)) else
    (if v < 71141 then (.conj (.xor (.input ⟨1307,true⟩) (.input ⟨1256,true⟩)) (.input ⟨1856,false⟩)) else (.side false 12 0 1 1))))) else
    (if v < 71183 then
    (if v < 71146 then
    (if v < 71143 then (.xor (.input ⟨1330,true⟩) (.input ⟨24,false⟩)) else (.conj (.xor (.input ⟨1323,true⟩) (.input ⟨1343,false⟩)) (.input ⟨232,true⟩))) else
    (if v < 71147 then (.xor (.input ⟨1330,true⟩) (.input ⟨92,false⟩)) else
    (if v < 71148 then (.bank (.xor (.input ⟨1330,true⟩) (.input ⟨9,false⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨182,false⟩)) else (.conj (.xor (.input ⟨1329,true⟩) (.input ⟨1400,false⟩)) (.input ⟨834,true⟩))))) else
    (if v < 71191 then
    (if v < 71190 then (.side false 12 0 1 6) else (.xor (.input ⟨1330,true⟩) (.input ⟨82,false⟩))) else
    (if v < 71192 then (.bank (.xor (.input ⟨1330,true⟩) (.input ⟨9,false⟩)) (.input ⟨4,false⟩) (.input ⟨173,false⟩)) else
    (if v < 71229 then (.conj (.xor (.input ⟨1328,true⟩) (.input ⟨1393,false⟩)) (.input ⟨729,false⟩)) else (.side false 12 0 1 11))))))

private def part5 (v : Nat) : E :=
  if v < 71616 then
    (if v < 71371 then
    (if v < 71289 then
    (if v < 71283 then
    (if v < 71231 then (.bank (.xor (.input ⟨1330,true⟩) (.input ⟨9,false⟩)) (.neg (.input ⟨8,false⟩)) (.input ⟨203,false⟩)) else (.bank (.neg (.input ⟨98,false⟩)) (.neg (.xor (.input ⟨1330,true⟩) (.input ⟨99,false⟩))) (.input ⟨987,true⟩))) else
    (if v < 71288 then (.side false 12 0 2 1) else (.xor (.input ⟨1324,true⟩) (.input ⟨92,false⟩)))) else
    (if v < 71294 then
    (if v < 71290 then (.bank (.xor (.input ⟨1324,true⟩) (.input ⟨9,false⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨182,false⟩)) else (.conj (.xor (.input ⟨1329,true⟩) (.input ⟨1354,true⟩)) (.input ⟨834,true⟩))) else
    (if v < 71298 then (.xor (.input ⟨1324,true⟩) (.input ⟨126,true⟩)) else
    (if v < 71299 then (.bank (.neg (.input ⟨41,false⟩)) (.neg (.xor (.input ⟨1324,true⟩) (.input ⟨36,false⟩))) (.input ⟨395,false⟩)) else (.conj (.xor (.input ⟨1336,true⟩) (.input ⟨1361,true⟩)) (.input ⟨1869,true⟩)))))) else
    (if v < 71432 then
    (if v < 71373 then
    (if v < 71372 then (.side false 12 0 2 11) else (.bank (.xor (.input ⟨1324,true⟩) (.input ⟨9,false⟩)) (.neg (.input ⟨8,false⟩)) (.input ⟨203,false⟩))) else
    (if v < 71425 then (.bank (.neg (.input ⟨35,false⟩)) (.neg (.xor (.input ⟨1324,true⟩) (.input ⟨36,false⟩))) (.input ⟨385,true⟩)) else
    (if v < 71431 then (.side false 12 1 2 1) else (.xor (.input ⟨1355,false⟩) (.input ⟨92,false⟩))))) else
    (if v < 71474 then
    (if v < 71467 then (.conj (.xor (.input ⟨1400,false⟩) (.input ⟨1354,true⟩)) (.input ⟨834,true⟩)) else (.side false 12 1 2 6)) else
    (if v < 71475 then (.xor (.input ⟨1355,false⟩) (.input ⟨82,false⟩)) else
    (if v < 71609 then (.conj (.xor (.input ⟨1393,false⟩) (.input ⟨1353,true⟩)) (.input ⟨729,false⟩)) else (.side false 13 0 1 6)))))) else
    (if v < 71655 then
    (if v < 71647 then
    (if v < 71618 then
    (if v < 71617 then (.xor (.input ⟨1435,true⟩) (.input ⟨83,false⟩)) else (.bank (.xor (.input ⟨1435,true⟩) (.input ⟨10,false⟩)) (.input ⟨4,false⟩) (.input ⟨174,false⟩))) else
    (if v < 71646 then (.conj (.xor (.input ⟨1433,true⟩) (.input ⟨1498,false⟩)) (.input ⟨730,false⟩)) else (.side false 13 0 1 10))) else
    (if v < 71651 then
    (if v < 71650 then (.xor (.input ⟨1435,true⟩) (.input ⟨113,false⟩)) else (.bank (.neg (.input ⟨97,false⟩)) (.neg (.xor (.input ⟨1435,true⟩) (.input ⟨100,false⟩))) (.input ⟨982,true⟩))) else
    (if v < 71653 then (.conj (.xor (.input ⟨1437,true⟩) (.input ⟨1513,true⟩)) (.input ⟨1198,true⟩)) else
    (if v < 71654 then (.xor (.input ⟨1435,true⟩) (.input ⟨118,false⟩)) else (.bank (.xor (.input ⟨1435,true⟩) (.input ⟨10,false⟩)) (.input ⟨8,false⟩) (.input ⟨204,false⟩)))))) else
    (if v < 71667 then
    (if v < 71660 then
    (if v < 71659 then (.conj (.xor (.input ⟨1438,true⟩) (.input ⟨1514,true⟩)) (.input ⟨1227,false⟩)) else (.side false 13 0 1 11)) else
    (if v < 71663 then (.xor (.input ⟨1435,true⟩) (.input ⟨118,false⟩)) else
    (if v < 71664 then (.bank (.neg (.input ⟨98,false⟩)) (.neg (.xor (.input ⟨1435,true⟩) (.input ⟨100,false⟩))) (.input ⟨988,true⟩)) else (.conj (.xor (.input ⟨1438,true⟩) (.input ⟨1514,true⟩)) (.input ⟨1303,true⟩))))) else
    (if v < 71669 then
    (if v < 71668 then (.bank (.input ⟨99,false⟩) (.neg (.xor (.input ⟨1435,true⟩) (.input ⟨100,false⟩))) (.input ⟨993,true⟩)) else (.side false 13 0 1 12)) else
    (if v < 71670 then (.bank (.xor (.input ⟨1435,true⟩) (.input ⟨10,false⟩)) (.neg (.input ⟨9,false⟩)) (.input ⟨209,false⟩)) else
    (if v < 71893 then (.bank (.neg (.input ⟨99,false⟩)) (.neg (.xor (.input ⟨1435,true⟩) (.input ⟨100,false⟩))) (.input ⟨993,true⟩)) else (.side false 13 1 2 6))))))

private def part6 (v : Nat) : E :=
  if v < 73558 then
    (if v < 73143 then
    (if v < 72107 then
    (if v < 71952 then
    (if v < 71901 then (.xor (.input ⟨1460,false⟩) (.input ⟨83,false⟩)) else (.conj (.xor (.input ⟨1498,false⟩) (.input ⟨1458,true⟩)) (.input ⟨730,false⟩))) else
    (if v < 71953 then (.side false 13 1 2 12) else (.bank (.xor (.input ⟨1460,false⟩) (.input ⟨100,false⟩)) (.neg (.input ⟨99,false⟩)) (.input ⟨993,false⟩)))) else
    (if v < 72933 then
    (if v < 72108 then (.side false 14 0 1 13) else (.bank (.xor (.input ⟨1540,true⟩) (.input ⟨11,false⟩)) (.neg (.input ⟨10,false⟩)) (.input ⟨214,false⟩))) else
    (if v < 72940 then (.side false 16 0 1 11) else
    (if v < 72945 then (.xor (.input ⟨1750,true⟩) (.input ⟨125,false⟩)) else (.conj (.xor (.input ⟨1754,true⟩) (.input ⟨1830,true⟩)) (.input ⟨1360,false⟩)))))) else
    (if v < 73224 then
    (if v < 73147 then
    (if v < 73144 then (.side false 16 1 2 4) else (.xor (.input ⟨1775,false⟩) (.input ⟨53,false⟩))) else
    (if v < 73217 then (.conj (.xor (.input ⟨1786,false⟩) (.input ⟨1770,true⟩)) (.input ⟨418,true⟩)) else (.side false 16 1 2 11))) else
    (if v < 73229 then
    (if v < 73228 then (.xor (.input ⟨1775,false⟩) (.input ⟨125,false⟩)) else (.bank (.input ⟨36,false⟩) (.neg (.xor (.input ⟨1775,false⟩) (.input ⟨40,false⟩))) (.input ⟨394,true⟩))) else
    (if v < 73554 then (.conj (.xor (.input ⟨1830,true⟩) (.input ⟨1779,true⟩)) (.input ⟨1360,false⟩)) else
    (if v < 73555 then (.side false 17 1 2 4) else (.xor (.input ⟨1865,false⟩) (.input ⟨54,false⟩))))))) else
    (if v < 73700 then
    (if v < 73691 then
    (if v < 73689 then
    (if v < 73688 then (.conj (.xor (.input ⟨1876,false⟩) (.input ⟨1861,true⟩)) (.input ⟨419,true⟩)) else (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩))) else
    (if v < 73690 then (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩)) else (.xor (.input ⟨327,true⟩) (.input ⟨369,true⟩)))) else
    (if v < 73697 then
    (if v < 73696 then (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) else (.xor (.input ⟨318,false⟩) (.input ⟨327,false⟩))) else
    (if v < 73698 then (.xor (.input ⟨369,true⟩) (.input ⟨32,false⟩)) else
    (if v < 73699 then (.xor (.input ⟨369,true⟩) (.input ⟨41,false⟩)) else (.xor (.input ⟨432,true⟩) (.input ⟨465,true⟩)))))) else
    (if v < 73705 then
    (if v < 73702 then
    (if v < 73701 then (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) else (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) else
    (if v < 73703 then (.xor (.input ⟨422,true⟩) (.input ⟨465,false⟩)) else
    (if v < 73704 then (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) else (.xor (.input ⟨432,true⟩) (.input ⟨54,false⟩))))) else
    (if v < 73707 then
    (if v < 73706 then (.xor (.input ⟨422,false⟩) (.input ⟨432,false⟩)) else (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩))) else
    (if v < 73708 then (.xor (.input ⟨465,true⟩) (.input ⟨54,false⟩)) else
    (if v < 73709 then (.xor (.input ⟨537,true⟩) (.input ⟨570,true⟩)) else (.xor (.input ⟨527,true⟩) (.input ⟨17,true⟩)))))))

private def part7 (v : Nat) : E :=
  if v < 73737 then
    (if v < 73724 then
    (if v < 73716 then
    (if v < 73714 then
    (if v < 73711 then (.xor (.input ⟨527,true⟩) (.input ⟨56,false⟩)) else (.xor (.input ⟨527,true⟩) (.input ⟨570,false⟩))) else
    (if v < 73715 then (.xor (.input ⟨527,false⟩) (.input ⟨537,false⟩)) else (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)))) else
    (if v < 73718 then
    (if v < 73717 then (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩)) else (.xor (.input ⟨642,true⟩) (.input ⟨675,true⟩))) else
    (if v < 73719 then (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) else
    (if v < 73723 then (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩)) else (.xor (.input ⟨632,false⟩) (.input ⟨642,false⟩)))))) else
    (if v < 73729 then
    (if v < 73726 then
    (if v < 73725 then (.xor (.input ⟨675,true⟩) (.input ⟨67,false⟩)) else (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) else
    (if v < 73727 then (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) else
    (if v < 73728 then (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩)) else (.xor (.input ⟨929,true⟩) (.input ⟨979,true⟩))))) else
    (if v < 73734 then
    (if v < 73730 then (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) else (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩))) else
    (if v < 73735 then (.xor (.input ⟨921,false⟩) (.input ⟨929,false⟩)) else
    (if v < 73736 then (.xor (.input ⟨979,true⟩) (.input ⟨88,true⟩)) else (.xor (.input ⟨979,true⟩) (.input ⟨104,false⟩))))))) else
    (if v < 73746 then
    (if v < 73741 then
    (if v < 73739 then
    (if v < 73738 then (.xor (.input ⟨1034,true⟩) (.input ⟨1091,true⟩)) else (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩))) else
    (if v < 73740 then (.xor (.input ⟨1027,true⟩) (.input ⟨89,true⟩)) else (.xor (.input ⟨1027,true⟩) (.input ⟨1091,false⟩)))) else
    (if v < 73743 then
    (if v < 73742 then (.xor (.input ⟨1034,true⟩) (.input ⟨21,true⟩)) else (.xor (.input ⟨1034,true⟩) (.input ⟨111,false⟩))) else
    (if v < 73744 then (.xor (.input ⟨1027,false⟩) (.input ⟨1034,false⟩)) else
    (if v < 73745 then (.xor (.input ⟨1091,true⟩) (.input ⟨89,true⟩)) else (.xor (.input ⟨1091,true⟩) (.input ⟨111,false⟩)))))) else
    (if v < 73751 then
    (if v < 73748 then
    (if v < 73747 then (.xor (.input ⟨1139,true⟩) (.input ⟨1196,true⟩)) else (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩))) else
    (if v < 73749 then (.xor (.input ⟨1132,true⟩) (.input ⟨90,true⟩)) else
    (if v < 73750 then (.xor (.input ⟨1132,true⟩) (.input ⟨1196,false⟩)) else (.xor (.input ⟨1139,true⟩) (.input ⟨22,true⟩))))) else
    (if v < 73753 then
    (if v < 73752 then (.xor (.input ⟨1139,true⟩) (.input ⟨117,false⟩)) else (.xor (.input ⟨1132,false⟩) (.input ⟨1139,false⟩))) else
    (if v < 73754 then (.xor (.input ⟨1196,true⟩) (.input ⟨90,true⟩)) else
    (if v < 73755 then (.xor (.input ⟨1196,true⟩) (.input ⟨117,false⟩)) else (.xor (.input ⟨1244,true⟩) (.input ⟨1301,true⟩)))))))

private def part8 (v : Nat) : E :=
  if v < 73774 then
    (if v < 73765 then
    (if v < 73760 then
    (if v < 73758 then
    (if v < 73757 then (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) else (.xor (.input ⟨1237,true⟩) (.input ⟨91,true⟩))) else
    (if v < 73759 then (.xor (.input ⟨1237,true⟩) (.input ⟨1301,false⟩)) else (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)))) else
    (if v < 73762 then
    (if v < 73761 then (.xor (.input ⟨1244,true⟩) (.input ⟨122,false⟩)) else (.xor (.input ⟨1237,false⟩) (.input ⟨1244,false⟩))) else
    (if v < 73763 then (.xor (.input ⟨1301,true⟩) (.input ⟨91,true⟩)) else
    (if v < 73764 then (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩)) else (.xor (.input ⟨1349,true⟩) (.input ⟨1406,true⟩)))))) else
    (if v < 73769 then
    (if v < 73767 then
    (if v < 73766 then (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) else (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩))) else
    (if v < 73768 then (.xor (.input ⟨1342,true⟩) (.input ⟨1406,false⟩)) else (.xor (.input ⟨1349,true⟩) (.input ⟨24,true⟩)))) else
    (if v < 73771 then
    (if v < 73770 then (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩)) else (.xor (.input ⟨1342,false⟩) (.input ⟨1349,false⟩))) else
    (if v < 73772 then (.xor (.input ⟨1406,true⟩) (.input ⟨92,true⟩)) else
    (if v < 73773 then (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩)) else (.xor (.input ⟨1454,true⟩) (.input ⟨1511,true⟩))))))) else
    (if v < 73783 then
    (if v < 73778 then
    (if v < 73776 then
    (if v < 73775 then (.xor (.input ⟨1447,true⟩) (.input ⟨25,true⟩)) else (.xor (.input ⟨1447,true⟩) (.input ⟨93,true⟩))) else
    (if v < 73777 then (.xor (.input ⟨1447,true⟩) (.input ⟨1511,false⟩)) else (.xor (.input ⟨1454,true⟩) (.input ⟨25,true⟩)))) else
    (if v < 73780 then
    (if v < 73779 then (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩)) else (.xor (.input ⟨1447,false⟩) (.input ⟨1454,false⟩))) else
    (if v < 73781 then (.xor (.input ⟨1511,true⟩) (.input ⟨93,true⟩)) else
    (if v < 73782 then (.xor (.input ⟨1511,true⟩) (.input ⟨129,false⟩)) else (.xor (.input ⟨1559,true⟩) (.input ⟨1616,true⟩)))))) else
    (if v < 73788 then
    (if v < 73785 then
    (if v < 73784 then (.xor (.input ⟨1552,true⟩) (.input ⟨26,true⟩)) else (.xor (.input ⟨1552,true⟩) (.input ⟨94,true⟩))) else
    (if v < 73786 then (.xor (.input ⟨1552,true⟩) (.input ⟨1616,false⟩)) else
    (if v < 73787 then (.xor (.input ⟨1559,true⟩) (.input ⟨26,true⟩)) else (.xor (.input ⟨1559,true⟩) (.input ⟨131,false⟩))))) else
    (if v < 73790 then
    (if v < 73789 then (.xor (.input ⟨1552,false⟩) (.input ⟨1559,false⟩)) else (.xor (.input ⟨1616,true⟩) (.input ⟨94,true⟩))) else
    (if v < 73791 then (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩)) else
    (if v < 73792 then (.xor (.input ⟨1664,true⟩) (.input ⟨1721,true⟩)) else (.xor (.input ⟨1657,true⟩) (.input ⟨27,true⟩)))))))

private def part9 (v : Nat) : E :=
  if v < 73861 then
    (if v < 73812 then
    (if v < 73798 then
    (if v < 73795 then
    (if v < 73794 then (.xor (.input ⟨1657,true⟩) (.input ⟨95,true⟩)) else (.xor (.input ⟨1657,true⟩) (.input ⟨1721,false⟩))) else
    (if v < 73797 then (.xor (.input ⟨1664,true⟩) (.input ⟨27,true⟩)) else (.xor (.input ⟨1657,false⟩) (.input ⟨1664,false⟩)))) else
    (if v < 73800 then
    (if v < 73799 then (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) else (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) else
    (if v < 73801 then (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) else
    (if v < 73807 then (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩)) else (.xor (.input ⟨136,false⟩) (.input ⟨145,false⟩)))))) else
    (if v < 73824 then
    (if v < 73814 then
    (if v < 73813 then (.bank (.neg (.xor (.input ⟨432,true⟩) (.input ⟨54,false⟩))) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1849,true⟩)) else (.xor (.input ⟨406,false⟩) (.input ⟨419,false⟩))) else
    (if v < 73816 then (.conj (.xor (.input ⟨136,false⟩) (.input ⟨145,false⟩)) (.xor (.input ⟨406,false⟩) (.input ⟨419,false⟩))) else (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨432,true⟩))) (.input ⟨1,true⟩)))) else
    (if v < 73853 then
    (if v < 73836 then (.xor (.input ⟨148,false⟩) (.input ⟨157,false⟩)) else (.xor (.input ⟨514,false⟩) (.input ⟨524,false⟩))) else
    (if v < 73857 then (.xor (.input ⟨619,false⟩) (.input ⟨629,false⟩)) else
    (if v < 73860 then (.bank (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1852,true⟩)) else (.conj (.xor (.input ⟨169,false⟩) (.input ⟨178,false⟩)) (.xor (.input ⟨721,false⟩) (.input ⟨734,false⟩)))))))) else
    (if v < 73905 then
    (if v < 73896 then
    (if v < 73890 then
    (if v < 73862 then (.xor (.input ⟨187,true⟩) (.input ⟨747,true⟩)) else (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨747,true⟩))) (.input ⟨4,true⟩))) else
    (if v < 73891 then (.xor (.input ⟨180,true⟩) (.input ⟨202,false⟩)) else (.xor (.input ⟨1113,false⟩) (.input ⟨1119,false⟩)))) else
    (if v < 73901 then
    (if v < 73900 then (.xor (.input ⟨1113,false⟩) (.input ⟨1126,false⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.xor (.input ⟨1196,true⟩) (.input ⟨90,true⟩)) (.input ⟨832,false⟩))) else
    (if v < 73902 then (.bank (.neg (.xor (.input ⟨1196,true⟩) (.input ⟨117,false⟩))) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1855,true⟩)) else
    (if v < 73903 then (.xor (.input ⟨1119,false⟩) (.input ⟨1126,false⟩)) else (.conj (.xor (.input ⟨180,true⟩) (.input ⟨202,false⟩)) (.xor (.input ⟨1119,false⟩) (.input ⟨1126,false⟩))))))) else
    (if v < 73914 then
    (if v < 73908 then
    (if v < 73907 then (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨1196,true⟩))) (.input ⟨7,true⟩)) else (.xor (.input ⟨181,true⟩) (.input ⟨208,false⟩))) else
    (if v < 73912 then (.xor (.input ⟨1218,false⟩) (.input ⟨1224,false⟩)) else
    (if v < 73913 then (.bank (.neg (.xor (.input ⟨1244,true⟩) (.input ⟨122,false⟩))) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1856,true⟩)) else (.xor (.input ⟨1218,false⟩) (.input ⟨1231,false⟩))))) else
    (if v < 73919 then
    (if v < 73916 then (.conj (.xor (.input ⟨181,true⟩) (.input ⟨208,false⟩)) (.xor (.input ⟨1218,false⟩) (.input ⟨1231,false⟩))) else (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨1244,true⟩))) (.input ⟨8,true⟩))) else
    (if v < 73924 then (.xor (.input ⟨1224,false⟩) (.input ⟨1231,false⟩)) else
    (if v < 73929 then (.xor (.input ⟨182,true⟩) (.input ⟨213,false⟩)) else (.bank (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1857,true⟩)))))))

private def part10 (v : Nat) : E :=
  if v < 73958 then
    (if v < 73941 then
    (if v < 73935 then
    (if v < 73933 then
    (if v < 73931 then (.xor (.input ⟨1323,false⟩) (.input ⟨1336,false⟩)) else (.conj (.xor (.input ⟨182,true⟩) (.input ⟨213,false⟩)) (.xor (.input ⟨1323,false⟩) (.input ⟨1336,false⟩)))) else
    (if v < 73934 then (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨1349,true⟩))) (.input ⟨9,true⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.xor (.input ⟨1406,true⟩) (.input ⟨92,true⟩)) (.input ⟨834,false⟩)))) else
    (if v < 73937 then
    (if v < 73936 then (.bank (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1857,true⟩)) else (.xor (.input ⟨1329,false⟩) (.input ⟨1336,false⟩))) else
    (if v < 73939 then (.conj (.xor (.input ⟨182,true⟩) (.input ⟨213,false⟩)) (.xor (.input ⟨1329,false⟩) (.input ⟨1336,false⟩))) else
    (if v < 73940 then (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨1406,true⟩))) (.input ⟨9,true⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.neg (.xor (.input ⟨1447,true⟩) (.input ⟨93,true⟩))) (.input ⟨835,false⟩)))))) else
    (if v < 73946 then
    (if v < 73943 then
    (if v < 73942 then (.xor (.input ⟨183,true⟩) (.input ⟨217,false⟩)) else (.xor (.input ⟨1428,false⟩) (.input ⟨1434,false⟩))) else
    (if v < 73945 then (.conj (.xor (.input ⟨183,true⟩) (.input ⟨217,false⟩)) (.xor (.input ⟨1428,false⟩) (.input ⟨1434,false⟩))) else (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨1447,true⟩))) (.input ⟨10,true⟩)))) else
    (if v < 73948 then
    (if v < 73947 then (.bank (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1858,true⟩)) else (.xor (.input ⟨1428,false⟩) (.input ⟨1441,false⟩))) else
    (if v < 73950 then (.conj (.xor (.input ⟨183,true⟩) (.input ⟨217,false⟩)) (.xor (.input ⟨1428,false⟩) (.input ⟨1441,false⟩))) else
    (if v < 73953 then (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨1454,true⟩))) (.input ⟨10,true⟩)) else (.xor (.input ⟨1434,false⟩) (.input ⟨1441,false⟩))))))) else
    (if v < 74001 then
    (if v < 73967 then
    (if v < 73964 then
    (if v < 73963 then (.xor (.input ⟨184,true⟩) (.input ⟨220,false⟩)) else (.bank (.neg (.xor (.input ⟨1559,true⟩) (.input ⟨131,false⟩))) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1859,true⟩))) else
    (if v < 73965 then (.xor (.input ⟨1533,false⟩) (.input ⟨1546,false⟩)) else (.conj (.xor (.input ⟨184,true⟩) (.input ⟨220,false⟩)) (.xor (.input ⟨1533,false⟩) (.input ⟨1546,false⟩))))) else
    (if v < 73993 then
    (if v < 73992 then (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨1559,true⟩))) (.input ⟨11,true⟩)) else (.xor (.input ⟨186,true⟩) (.input ⟨223,false⟩))) else
    (if v < 73999 then (.xor (.input ⟨1743,false⟩) (.input ⟨1749,false⟩)) else
    (if v < 74000 then (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.neg (.input ⟨96,true⟩)) (.input ⟨838,false⟩)) else (.conj (.xor (.input ⟨186,true⟩) (.input ⟨223,false⟩)) (.input ⟨1749,false⟩)))))) else
    (if v < 74027 then
    (if v < 74008 then
    (if v < 74007 then (.xor (.input ⟨187,true⟩) (.input ⟨13,true⟩)) else (.conj (.input ⟨136,false⟩) (.xor (.input ⟨406,false⟩) (.input ⟨419,false⟩)))) else
    (if v < 74025 then (.xor (.input ⟨432,true⟩) (.input ⟨1,true⟩)) else
    (if v < 74026 then (.bank (.xor (.input ⟨675,true⟩) (.input ⟨67,false⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨829,true⟩)) else (.conj (.input ⟨159,false⟩) (.xor (.input ⟨619,false⟩) (.input ⟨629,false⟩)))))) else
    (if v < 74043 then
    (if v < 74042 then (.xor (.input ⟨675,true⟩) (.input ⟨3,true⟩)) else (.bank (.neg (.xor (.input ⟨1132,true⟩) (.input ⟨90,true⟩))) (.neg (.input ⟨5,false⟩)) (.input ⟨832,true⟩))) else
    (if v < 74044 then (.conj (.input ⟨180,true⟩) (.xor (.input ⟨1113,false⟩) (.input ⟨1119,false⟩))) else
    (if v < 74045 then (.xor (.input ⟨1132,true⟩) (.input ⟨7,true⟩)) else (.conj (.input ⟨180,true⟩) (.xor (.input ⟨1113,false⟩) (.input ⟨1126,false⟩))))))))

private def part11 (v : Nat) : E :=
  if v < 74192 then
    (if v < 74070 then
    (if v < 74053 then
    (if v < 74051 then
    (if v < 74050 then (.xor (.input ⟨1139,true⟩) (.input ⟨7,true⟩)) else (.bank (.neg (.xor (.input ⟨1237,true⟩) (.input ⟨91,true⟩))) (.neg (.input ⟨5,false⟩)) (.input ⟨833,true⟩))) else
    (if v < 74052 then (.conj (.input ⟨181,true⟩) (.xor (.input ⟨1218,false⟩) (.input ⟨1224,false⟩))) else (.xor (.input ⟨1237,true⟩) (.input ⟨8,true⟩)))) else
    (if v < 74061 then
    (if v < 74054 then (.conj (.input ⟨181,true⟩) (.xor (.input ⟨1218,false⟩) (.input ⟨1231,false⟩))) else (.xor (.input ⟨1244,true⟩) (.input ⟨8,true⟩))) else
    (if v < 74062 then (.conj (.input ⟨182,true⟩) (.xor (.input ⟨1323,false⟩) (.input ⟨1336,false⟩))) else
    (if v < 74069 then (.xor (.input ⟨1349,true⟩) (.input ⟨9,true⟩)) else (.conj (.input ⟨183,true⟩) (.xor (.input ⟨1428,false⟩) (.input ⟨1441,false⟩))))))) else
    (if v < 74078 then
    (if v < 74072 then
    (if v < 74071 then (.xor (.input ⟨1454,true⟩) (.input ⟨10,true⟩)) else (.bank (.xor (.input ⟨1511,true⟩) (.input ⟨93,true⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨835,true⟩))) else
    (if v < 74073 then (.conj (.input ⟨183,true⟩) (.xor (.input ⟨1434,false⟩) (.input ⟨1441,false⟩))) else
    (if v < 74077 then (.xor (.input ⟨1511,true⟩) (.input ⟨10,true⟩)) else (.conj (.input ⟨184,true⟩) (.xor (.input ⟨1533,false⟩) (.input ⟨1546,false⟩)))))) else
    (if v < 74091 then
    (if v < 74090 then (.xor (.input ⟨1559,true⟩) (.input ⟨11,true⟩)) else (.bank (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.neg (.input ⟨5,false⟩)) (.input ⟨838,true⟩))) else
    (if v < 74092 then (.conj (.input ⟨186,true⟩) (.xor (.input ⟨1743,false⟩) (.input ⟨1749,false⟩))) else
    (if v < 74189 then (.xor (.input ⟨1762,true⟩) (.input ⟨13,true⟩)) else (.conj (.input ⟨223,false⟩) (.input ⟨1749,false⟩))))))) else
    (if v < 74286 then
    (if v < 74268 then
    (if v < 74262 then
    (if v < 74245 then (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.input ⟨224,false⟩)) else (.xor (.input ⟨319,true⟩) (.input ⟨361,true⟩))) else
    (if v < 74267 then (.xor (.input ⟨320,true⟩) (.input ⟨362,true⟩)) else (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.xor (.input ⟨1139,true⟩) (.input ⟨22,true⟩)) (.input ⟨230,false⟩)))) else
    (if v < 74270 then
    (if v < 74269 then (.xor (.input ⟨1127,true⟩) (.input ⟨1151,false⟩)) else (.conj (.xor (.input ⟨320,true⟩) (.input ⟨362,true⟩)) (.xor (.input ⟨1127,true⟩) (.input ⟨1151,false⟩)))) else
    (if v < 74271 then (.xor (.input ⟨318,true⟩) (.input ⟨1139,true⟩)) else
    (if v < 74284 then (.xor (.neg (.xor (.input ⟨318,true⟩) (.input ⟨1139,true⟩))) (.input ⟨34,true⟩)) else (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) (.input ⟨231,false⟩)))))) else
    (if v < 74319 then
    (if v < 74288 then
    (if v < 74287 then (.conj (.xor (.input ⟨321,true⟩) (.input ⟨363,true⟩)) (.xor (.input ⟨1232,true⟩) (.input ⟨1256,false⟩))) else (.xor (.input ⟨318,true⟩) (.input ⟨1244,true⟩))) else
    (if v < 74313 then (.xor (.neg (.xor (.input ⟨318,true⟩) (.input ⟨1244,true⟩))) (.input ⟨35,true⟩)) else
    (if v < 74318 then (.xor (.input ⟨323,true⟩) (.input ⟨365,true⟩)) else (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.xor (.input ⟨1454,true⟩) (.input ⟨25,true⟩)) (.input ⟨233,false⟩))))) else
    (if v < 74321 then
    (if v < 74320 then (.xor (.input ⟨1442,true⟩) (.input ⟨1466,false⟩)) else (.conj (.xor (.input ⟨323,true⟩) (.input ⟨365,true⟩)) (.xor (.input ⟨1442,true⟩) (.input ⟨1466,false⟩)))) else
    (if v < 74322 then (.xor (.input ⟨318,true⟩) (.input ⟨1454,true⟩)) else
    (if v < 74331 then (.xor (.neg (.xor (.input ⟨318,true⟩) (.input ⟨1454,true⟩))) (.input ⟨37,true⟩)) else (.xor (.input ⟨1547,true⟩) (.input ⟨1564,false⟩)))))))

private def part12 (v : Nat) : E :=
  if v < 74612 then
    (if v < 74578 then
    (if v < 74347 then
    (if v < 74338 then
    (if v < 74337 then (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.xor (.input ⟨1559,true⟩) (.input ⟨26,true⟩)) (.input ⟨234,false⟩)) else (.conj (.xor (.input ⟨324,true⟩) (.input ⟨366,true⟩)) (.xor (.input ⟨1547,true⟩) (.input ⟨1571,false⟩)))) else
    (if v < 74339 then (.xor (.input ⟨318,true⟩) (.input ⟨1559,true⟩)) else (.xor (.neg (.xor (.input ⟨318,true⟩) (.input ⟨1559,true⟩))) (.input ⟨38,true⟩)))) else
    (if v < 74353 then
    (if v < 74352 then (.xor (.input ⟨325,true⟩) (.input ⟨367,true⟩)) else (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.xor (.input ⟨1664,true⟩) (.input ⟨27,true⟩)) (.input ⟨235,false⟩))) else
    (if v < 74354 then (.xor (.input ⟨1652,true⟩) (.input ⟨1676,false⟩)) else
    (if v < 74356 then (.conj (.xor (.input ⟨325,true⟩) (.input ⟨367,true⟩)) (.xor (.input ⟨1652,true⟩) (.input ⟨1676,false⟩))) else (.xor (.neg (.xor (.input ⟨318,true⟩) (.input ⟨1664,true⟩))) (.input ⟨39,true⟩)))))) else
    (if v < 74598 then
    (if v < 74596 then
    (if v < 74592 then (.xor (.input ⟨361,true⟩) (.input ⟨377,false⟩)) else (.xor (.input ⟨362,true⟩) (.input ⟨384,false⟩))) else
    (if v < 74597 then (.bank (.neg (.xor (.input ⟨1139,true⟩) (.input ⟨117,false⟩))) (.neg (.xor (.input ⟨369,true⟩) (.input ⟨41,false⟩))) (.input ⟨1867,true⟩)) else (.conj (.xor (.input ⟨362,true⟩) (.input ⟨384,false⟩)) (.xor (.input ⟨1127,true⟩) (.input ⟨1151,false⟩))))) else
    (if v < 74606 then
    (if v < 74599 then (.xor (.input ⟨369,true⟩) (.input ⟨1139,true⟩)) else (.xor (.neg (.xor (.input ⟨369,true⟩) (.input ⟨1139,true⟩))) (.input ⟨34,true⟩))) else
    (if v < 74610 then (.xor (.input ⟨363,true⟩) (.input ⟨390,false⟩)) else
    (if v < 74611 then (.bank (.neg (.xor (.input ⟨1244,true⟩) (.input ⟨122,false⟩))) (.neg (.xor (.input ⟨369,true⟩) (.input ⟨41,false⟩))) (.input ⟨1868,true⟩)) else (.conj (.xor (.input ⟨363,true⟩) (.input ⟨390,false⟩)) (.xor (.input ⟨1232,true⟩) (.input ⟨1256,false⟩)))))))) else
    (if v < 74683 then
    (if v < 74639 then
    (if v < 74620 then
    (if v < 74613 then (.xor (.input ⟨369,true⟩) (.input ⟨1244,true⟩)) else (.xor (.neg (.xor (.input ⟨369,true⟩) (.input ⟨1244,true⟩))) (.input ⟨35,true⟩))) else
    (if v < 74638 then (.xor (.input ⟨364,true⟩) (.input ⟨395,false⟩)) else (.bank (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.neg (.xor (.input ⟨369,true⟩) (.input ⟨41,false⟩))) (.input ⟨1870,true⟩)))) else
    (if v < 74641 then
    (if v < 74640 then (.conj (.xor (.input ⟨365,true⟩) (.input ⟨399,false⟩)) (.xor (.input ⟨1442,true⟩) (.input ⟨1466,false⟩))) else (.xor (.input ⟨369,true⟩) (.input ⟨1454,true⟩))) else
    (if v < 74676 then (.xor (.neg (.xor (.input ⟨369,true⟩) (.input ⟨1454,true⟩))) (.input ⟨37,true⟩)) else
    (if v < 74682 then (.xor (.input ⟨368,true⟩) (.input ⟨405,false⟩)) else (.bank (.xor (.input ⟨369,true⟩) (.input ⟨32,false⟩)) (.neg (.input ⟨96,true⟩)) (.input ⟨850,false⟩)))))) else
    (if v < 74709 then
    (if v < 74706 then
    (if v < 74684 then (.conj (.xor (.input ⟨368,true⟩) (.input ⟨405,false⟩)) (.input ⟨1774,false⟩)) else (.xor (.input ⟨369,true⟩) (.input ⟨40,true⟩))) else
    (if v < 74707 then (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.input ⟨239,false⟩)) else
    (if v < 74708 then (.xor (.input ⟨421,true⟩) (.input ⟨445,false⟩)) else (.xor (.input ⟨736,true⟩) (.input ⟨770,false⟩))))) else
    (if v < 74715 then
    (if v < 74711 then (.conj (.xor (.input ⟨421,true⟩) (.input ⟨445,false⟩)) (.xor (.input ⟨736,true⟩) (.input ⟨770,false⟩))) else (.xor (.neg (.xor (.input ⟨422,true⟩) (.input ⟨747,true⟩))) (.input ⟨43,true⟩))) else
    (if v < 74716 then (.conj (.xor (.input ⟨421,true⟩) (.input ⟨445,false⟩)) (.input ⟨770,false⟩)) else
    (if v < 74734 then (.xor (.input ⟨422,true⟩) (.input ⟨43,true⟩)) else (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.input ⟨241,false⟩)))))))

private def part13 (v : Nat) : E :=
  if v < 75012 then
    (if v < 74855 then
    (if v < 74740 then
    (if v < 74737 then
    (if v < 74736 then (.bank (.neg (.xor (.input ⟨1027,true⟩) (.input ⟨89,true⟩))) (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.input ⟨854,true⟩)) else (.xor (.input ⟨424,true⟩) (.input ⟨457,true⟩))) else
    (if v < 74738 then (.xor (.input ⟨1023,true⟩) (.input ⟨1050,false⟩)) else (.conj (.xor (.input ⟨424,true⟩) (.input ⟨457,true⟩)) (.xor (.input ⟨1023,true⟩) (.input ⟨1050,false⟩))))) else
    (if v < 74832 then
    (if v < 74798 then (.xor (.neg (.xor (.input ⟨422,true⟩) (.input ⟨1027,true⟩))) (.input ⟨46,true⟩)) else (.xor (.input ⟨1365,false⟩) (.input ⟨1372,false⟩))) else
    (if v < 74853 then (.xor (.input ⟨1575,false⟩) (.input ⟨1582,false⟩)) else
    (if v < 74854 then (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨248,false⟩)) else (.bank (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.input ⟨861,true⟩)))))) else
    (if v < 74864 then
    (if v < 74857 then
    (if v < 74856 then (.xor (.input ⟨431,true⟩) (.input ⟨464,true⟩)) else (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩))) else
    (if v < 74859 then (.conj (.xor (.input ⟨431,true⟩) (.input ⟨464,true⟩)) (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩))) else
    (if v < 74863 then (.xor (.neg (.xor (.input ⟨422,true⟩) (.input ⟨1762,true⟩))) (.input ⟨53,true⟩)) else (.bank (.neg (.input ⟨96,true⟩)) (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.input ⟨861,true⟩))))) else
    (if v < 75008 then
    (if v < 74865 then (.conj (.xor (.input ⟨431,true⟩) (.input ⟨464,true⟩)) (.input ⟨1785,false⟩)) else (.xor (.input ⟨422,true⟩) (.input ⟨53,true⟩))) else
    (if v < 75009 then (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨248,false⟩)) else
    (if v < 75010 then (.xor (.input ⟨431,true⟩) (.input ⟨510,false⟩)) else (.conj (.xor (.input ⟨431,true⟩) (.input ⟨510,false⟩)) (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩)))))))) else
    (if v < 75208 then
    (if v < 75103 then
    (if v < 75044 then
    (if v < 75043 then (.xor (.neg (.xor (.input ⟨432,true⟩) (.input ⟨1762,true⟩))) (.input ⟨53,true⟩)) else (.bank (.neg (.input ⟨87,false⟩)) (.neg (.xor (.input ⟨465,true⟩) (.input ⟨54,false⟩))) (.input ⟨1875,true⟩))) else
    (if v < 75045 then (.conj (.xor (.input ⟨445,false⟩) (.input ⟨455,false⟩)) (.input ⟨770,false⟩)) else (.xor (.input ⟨465,true⟩) (.input ⟨43,true⟩)))) else
    (if v < 75165 then
    (if v < 75159 then (.xor (.input ⟨460,true⟩) (.input ⟨500,false⟩)) else (.xor (.input ⟨464,true⟩) (.input ⟨510,false⟩))) else
    (if v < 75166 then (.bank (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩)) (.neg (.input ⟨96,true⟩)) (.input ⟨861,false⟩)) else
    (if v < 75167 then (.conj (.xor (.input ⟨464,true⟩) (.input ⟨510,false⟩)) (.input ⟨1785,false⟩)) else (.xor (.input ⟨465,true⟩) (.input ⟨53,true⟩)))))) else
    (if v < 75633 then
    (if v < 75304 then
    (if v < 75293 then (.xor (.input ⟨1024,true⟩) (.input ⟨1067,false⟩)) else (.xor (.input ⟨1549,true⟩) (.input ⟨1592,false⟩))) else
    (if v < 75321 then (.xor (.input ⟨535,true⟩) (.input ⟨568,true⟩)) else
    (if v < 75627 then (.xor (.input ⟨536,true⟩) (.input ⟨569,true⟩)) else (.xor (.input ⟨634,true⟩) (.input ⟨667,true⟩))))) else
    (if v < 75659 then
    (if v < 75638 then (.xor (.input ⟨1025,true⟩) (.input ⟨1076,false⟩)) else (.xor (.input ⟨1069,false⟩) (.input ⟨1076,false⟩))) else
    (if v < 75660 then (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.input ⟨264,false⟩)) else
    (if v < 75661 then (.bank (.neg (.xor (.input ⟨1237,true⟩) (.input ⟨91,true⟩))) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨875,true⟩)) else (.xor (.input ⟨636,true⟩) (.input ⟨669,true⟩)))))))

private def part14 (v : Nat) : E :=
  if v < 75910 then
    (if v < 75718 then
    (if v < 75679 then
    (if v < 75665 then
    (if v < 75663 then (.xor (.input ⟨1235,true⟩) (.input ⟨1279,false⟩)) else (.conj (.xor (.input ⟨636,true⟩) (.input ⟨669,true⟩)) (.xor (.input ⟨1235,true⟩) (.input ⟨1279,false⟩)))) else
    (if v < 75678 then (.xor (.neg (.xor (.input ⟨632,true⟩) (.input ⟨1237,true⟩))) (.input ⟨71,true⟩)) else (.xor (.input ⟨637,true⟩) (.input ⟨670,true⟩)))) else
    (if v < 75712 then
    (if v < 75695 then (.xor (.input ⟨1340,true⟩) (.input ⟨1384,false⟩)) else (.xor (.input ⟨638,true⟩) (.input ⟨671,true⟩))) else
    (if v < 75713 then (.xor (.input ⟨639,true⟩) (.input ⟨672,true⟩)) else
    (if v < 75717 then (.xor (.input ⟨1550,true⟩) (.input ⟨1594,false⟩)) else (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.xor (.input ⟨1559,true⟩) (.input ⟨26,true⟩)) (.input ⟨267,false⟩)))))) else
    (if v < 75729 then
    (if v < 75720 then
    (if v < 75719 then (.xor (.input ⟨1550,true⟩) (.input ⟨1601,false⟩)) else (.conj (.xor (.input ⟨639,true⟩) (.input ⟨672,true⟩)) (.xor (.input ⟨1550,true⟩) (.input ⟨1601,false⟩)))) else
    (if v < 75721 then (.xor (.input ⟨632,true⟩) (.input ⟨1559,true⟩)) else (.xor (.neg (.xor (.input ⟨632,true⟩) (.input ⟨1559,true⟩))) (.input ⟨74,true⟩)))) else
    (if v < 75900 then
    (if v < 75884 then (.xor (.input ⟨640,true⟩) (.input ⟨673,true⟩)) else (.bank (.neg (.input ⟨87,false⟩)) (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.input ⟨1894,true⟩))) else
    (if v < 75908 then (.xor (.input ⟨667,true⟩) (.input ⟨692,false⟩)) else
    (if v < 75909 then (.bank (.xor (.input ⟨675,true⟩) (.input ⟨67,false⟩)) (.xor (.input ⟨1091,true⟩) (.input ⟨89,true⟩)) (.input ⟨873,false⟩)) else (.bank (.neg (.xor (.input ⟨1091,true⟩) (.input ⟨111,false⟩))) (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.input ⟨1896,true⟩))))))) else
    (if v < 76057 then
    (if v < 76042 then
    (if v < 75928 then
    (if v < 75912 then (.conj (.xor (.input ⟨667,true⟩) (.input ⟨692,false⟩)) (.xor (.input ⟨1069,false⟩) (.input ⟨1076,false⟩))) else (.xor (.neg (.xor (.input ⟨675,true⟩) (.input ⟨1091,true⟩))) (.input ⟨69,true⟩))) else
    (if v < 76037 then (.xor (.input ⟨669,true⟩) (.input ⟨705,false⟩)) else (.xor (.input ⟨1077,false⟩) (.input ⟨1084,false⟩)))) else
    (if v < 76053 then
    (if v < 76043 then (.xor (.input ⟨740,true⟩) (.input ⟨804,false⟩)) else (.xor (.input ⟨1131,true⟩) (.input ⟨1182,false⟩))) else
    (if v < 76054 then (.bank (.neg (.xor (.input ⟨1196,true⟩) (.input ⟨117,false⟩))) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1905,true⟩)) else
    (if v < 76055 then (.xor (.input ⟨1182,false⟩) (.input ⟨1189,false⟩)) else (.conj (.xor (.input ⟨740,true⟩) (.input ⟨804,false⟩)) (.xor (.input ⟨1182,false⟩) (.input ⟨1189,false⟩))))))) else
    (if v < 76063 then
    (if v < 76059 then
    (if v < 76058 then (.xor (.neg (.xor (.input ⟨747,true⟩) (.input ⟨1196,true⟩))) (.input ⟨80,true⟩)) else (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.input ⟨273,false⟩))) else
    (if v < 76060 then (.xor (.input ⟨741,true⟩) (.input ⟨810,false⟩)) else
    (if v < 76061 then (.xor (.input ⟨1236,true⟩) (.input ⟨1287,false⟩)) else (.conj (.xor (.input ⟨741,true⟩) (.input ⟨810,false⟩)) (.xor (.input ⟨1236,true⟩) (.input ⟨1287,false⟩)))))) else
    (if v < 76071 then
    (if v < 76070 then (.xor (.neg (.xor (.input ⟨747,true⟩) (.input ⟨1237,true⟩))) (.input ⟨81,true⟩)) else (.bank (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1906,true⟩))) else
    (if v < 76072 then (.xor (.input ⟨1287,false⟩) (.input ⟨1294,false⟩)) else
    (if v < 76074 then (.conj (.xor (.input ⟨741,true⟩) (.input ⟨810,false⟩)) (.xor (.input ⟨1287,false⟩) (.input ⟨1294,false⟩))) else (.xor (.neg (.xor (.input ⟨747,true⟩) (.input ⟨1301,true⟩))) (.input ⟨81,true⟩)))))))

private def part15 (v : Nat) : E :=
  if v < 76140 then
    (if v < 76097 then
    (if v < 76080 then
    (if v < 76077 then
    (if v < 76076 then (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.input ⟨274,false⟩)) else (.xor (.input ⟨742,true⟩) (.input ⟨815,false⟩))) else
    (if v < 76078 then (.xor (.input ⟨1341,true⟩) (.input ⟨1392,false⟩)) else (.conj (.xor (.input ⟨742,true⟩) (.input ⟨815,false⟩)) (.xor (.input ⟨1341,true⟩) (.input ⟨1392,false⟩))))) else
    (if v < 76093 then
    (if v < 76092 then (.xor (.neg (.xor (.input ⟨747,true⟩) (.input ⟨1342,true⟩))) (.input ⟨82,true⟩)) else (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.xor (.input ⟨1447,true⟩) (.input ⟨25,true⟩)) (.input ⟨275,false⟩))) else
    (if v < 76094 then (.xor (.input ⟨743,true⟩) (.input ⟨819,false⟩)) else
    (if v < 76095 then (.xor (.input ⟨1446,true⟩) (.input ⟨1497,false⟩)) else (.conj (.xor (.input ⟨743,true⟩) (.input ⟨819,false⟩)) (.xor (.input ⟨1446,true⟩) (.input ⟨1497,false⟩))))))) else
    (if v < 76110 then
    (if v < 76105 then
    (if v < 76104 then (.xor (.neg (.xor (.input ⟨747,true⟩) (.input ⟨1447,true⟩))) (.input ⟨83,true⟩)) else (.bank (.neg (.xor (.input ⟨1511,true⟩) (.input ⟨129,false⟩))) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1908,true⟩))) else
    (if v < 76106 then (.xor (.input ⟨1497,false⟩) (.input ⟨1504,false⟩)) else
    (if v < 76108 then (.conj (.xor (.input ⟨743,true⟩) (.input ⟨819,false⟩)) (.xor (.input ⟨1497,false⟩) (.input ⟨1504,false⟩))) else (.xor (.neg (.xor (.input ⟨747,true⟩) (.input ⟨1511,true⟩))) (.input ⟨83,true⟩))))) else
    (if v < 76127 then
    (if v < 76111 then (.xor (.input ⟨744,true⟩) (.input ⟨822,false⟩)) else (.xor (.input ⟨1551,true⟩) (.input ⟨1602,false⟩))) else
    (if v < 76138 then (.xor (.input ⟨745,true⟩) (.input ⟨824,false⟩)) else
    (if v < 76139 then (.bank (.neg (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1910,true⟩)) else (.xor (.input ⟨1707,false⟩) (.input ⟨1714,false⟩))))))) else
    (if v < 76249 then
    (if v < 76239 then
    (if v < 76237 then
    (if v < 76142 then (.conj (.xor (.input ⟨745,true⟩) (.input ⟨824,false⟩)) (.xor (.input ⟨1707,false⟩) (.input ⟨1714,false⟩))) else (.xor (.neg (.xor (.input ⟨747,true⟩) (.input ⟨1721,true⟩))) (.input ⟨85,true⟩))) else
    (if v < 76238 then (.bank (.neg (.xor (.input ⟨1091,true⟩) (.input ⟨111,false⟩))) (.neg (.input ⟨87,false⟩)) (.input ⟨1904,true⟩)) else (.conj (.input ⟨797,false⟩) (.xor (.input ⟨1077,false⟩) (.input ⟨1084,false⟩))))) else
    (if v < 76246 then
    (if v < 76245 then (.xor (.input ⟨1091,true⟩) (.input ⟨79,true⟩)) else (.bank (.neg (.xor (.input ⟨1196,true⟩) (.input ⟨117,false⟩))) (.neg (.input ⟨87,false⟩)) (.input ⟨1905,true⟩))) else
    (if v < 76247 then (.conj (.input ⟨804,false⟩) (.xor (.input ⟨1182,false⟩) (.input ⟨1189,false⟩))) else
    (if v < 76248 then (.xor (.input ⟨1196,true⟩) (.input ⟨80,true⟩)) else (.conj (.input ⟨810,false⟩) (.xor (.input ⟨1236,true⟩) (.input ⟨1287,false⟩))))))) else
    (if v < 76278 then
    (if v < 76254 then
    (if v < 76253 then (.xor (.input ⟨1237,true⟩) (.input ⟨81,true⟩)) else (.bank (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.neg (.input ⟨87,false⟩)) (.input ⟨1906,true⟩))) else
    (if v < 76255 then (.conj (.input ⟨810,false⟩) (.xor (.input ⟨1287,false⟩) (.input ⟨1294,false⟩))) else
    (if v < 76277 then (.xor (.input ⟨1301,true⟩) (.input ⟨81,true⟩)) else (.bank (.neg (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩))) (.neg (.input ⟨87,false⟩)) (.input ⟨1909,true⟩))))) else
    (if v < 76285 then
    (if v < 76279 then (.conj (.input ⟨822,false⟩) (.xor (.input ⟨1602,false⟩) (.input ⟨1609,false⟩))) else (.xor (.input ⟨1616,true⟩) (.input ⟨84,true⟩))) else
    (if v < 76286 then (.bank (.neg (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) (.neg (.input ⟨87,false⟩)) (.input ⟨1910,true⟩)) else
    (if v < 76287 then (.conj (.input ⟨824,false⟩) (.xor (.input ⟨1707,false⟩) (.input ⟨1714,false⟩))) else (.xor (.input ⟨1721,true⟩) (.input ⟨85,true⟩)))))))

private def part16 (v : Nat) : E :=
  if v < 76523 then
    (if v < 76322 then
    (if v < 76305 then
    (if v < 76299 then
    (if v < 76298 then (.bank (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.xor (.input ⟨1034,true⟩) (.input ⟨21,true⟩)) (.input ⟨279,false⟩)) else (.xor (.input ⟨922,true⟩) (.input ⟨972,true⟩))) else
    (if v < 76303 then (.xor (.input ⟨1133,true⟩) (.input ⟨1190,true⟩)) else (.bank (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.xor (.input ⟨1139,true⟩) (.input ⟨22,true⟩)) (.input ⟨280,false⟩)))) else
    (if v < 76307 then
    (if v < 76306 then (.conj (.xor (.input ⟨922,true⟩) (.input ⟨972,true⟩)) (.xor (.input ⟨1133,true⟩) (.input ⟨1202,false⟩))) else (.xor (.input ⟨921,true⟩) (.input ⟨1139,true⟩))) else
    (if v < 76309 then (.xor (.neg (.xor (.input ⟨921,true⟩) (.input ⟨1139,true⟩))) (.input ⟨97,true⟩)) else
    (if v < 76320 then (.xor (.input ⟨1190,true⟩) (.input ⟨1202,false⟩)) else (.bank (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) (.input ⟨281,false⟩)))))) else
    (if v < 76510 then
    (if v < 76324 then
    (if v < 76323 then (.conj (.xor (.input ⟨923,true⟩) (.input ⟨973,true⟩)) (.xor (.input ⟨1238,true⟩) (.input ⟨1307,false⟩))) else (.xor (.input ⟨921,true⟩) (.input ⟨1244,true⟩))) else
    (if v < 76326 then (.xor (.neg (.xor (.input ⟨921,true⟩) (.input ⟨1244,true⟩))) (.input ⟨98,true⟩)) else (.xor (.input ⟨1295,true⟩) (.input ⟨1307,false⟩)))) else
    (if v < 76512 then
    (if v < 76511 then (.bank (.neg (.xor (.input ⟨1034,true⟩) (.input ⟨111,false⟩))) (.neg (.xor (.input ⟨979,true⟩) (.input ⟨104,false⟩))) (.input ⟨1911,true⟩)) else (.bank (.xor (.input ⟨979,true⟩) (.input ⟨88,true⟩)) (.xor (.input ⟨1091,true⟩) (.input ⟨89,true⟩)) (.input ⟨881,false⟩))) else
    (if v < 76514 then (.bank (.neg (.xor (.input ⟨1091,true⟩) (.input ⟨111,false⟩))) (.neg (.xor (.input ⟨979,true⟩) (.input ⟨104,false⟩))) (.input ⟨1911,true⟩)) else
    (if v < 76522 then (.xor (.input ⟨972,true⟩) (.input ⟨986,false⟩)) else (.bank (.xor (.input ⟨979,true⟩) (.input ⟨88,true⟩)) (.xor (.input ⟨1196,true⟩) (.input ⟨90,true⟩)) (.input ⟨882,false⟩))))))) else
    (if v < 76609 then
    (if v < 76532 then
    (if v < 76526 then
    (if v < 76524 then (.bank (.neg (.xor (.input ⟨1196,true⟩) (.input ⟨117,false⟩))) (.neg (.xor (.input ⟨979,true⟩) (.input ⟨104,false⟩))) (.input ⟨1912,true⟩)) else (.conj (.xor (.input ⟨972,true⟩) (.input ⟨986,false⟩)) (.xor (.input ⟨1190,true⟩) (.input ⟨1202,false⟩)))) else
    (if v < 76528 then (.xor (.neg (.xor (.input ⟨979,true⟩) (.input ⟨1196,true⟩))) (.input ⟨97,true⟩)) else (.xor (.input ⟨973,true⟩) (.input ⟨992,false⟩)))) else
    (if v < 76534 then
    (if v < 76533 then (.bank (.neg (.xor (.input ⟨1244,true⟩) (.input ⟨122,false⟩))) (.neg (.xor (.input ⟨979,true⟩) (.input ⟨104,false⟩))) (.input ⟨1913,true⟩)) else (.conj (.xor (.input ⟨973,true⟩) (.input ⟨992,false⟩)) (.xor (.input ⟨1238,true⟩) (.input ⟨1307,false⟩)))) else
    (if v < 76535 then (.xor (.input ⟨979,true⟩) (.input ⟨1244,true⟩)) else
    (if v < 76542 then (.xor (.neg (.xor (.input ⟨979,true⟩) (.input ⟨1244,true⟩))) (.input ⟨98,true⟩)) else (.xor (.input ⟨974,true⟩) (.input ⟨997,false⟩)))))) else
    (if v < 76879 then
    (if v < 76795 then
    (if v < 76610 then (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.xor (.input ⟨1139,true⟩) (.input ⟨22,true⟩)) (.input ⟨287,false⟩)) else (.bank (.xor (.input ⟨1196,true⟩) (.input ⟨90,true⟩)) (.neg (.xor (.input ⟨1027,true⟩) (.input ⟨89,true⟩))) (.input ⟨889,true⟩))) else
    (if v < 76796 then (.bank (.xor (.input ⟨1091,true⟩) (.input ⟨89,true⟩)) (.xor (.input ⟨1196,true⟩) (.input ⟨90,true⟩)) (.input ⟨889,false⟩)) else
    (if v < 76798 then (.bank (.neg (.xor (.input ⟨1196,true⟩) (.input ⟨117,false⟩))) (.neg (.xor (.input ⟨1091,true⟩) (.input ⟨111,false⟩))) (.input ⟨1918,true⟩)) else (.xor (.input ⟨1085,true⟩) (.input ⟨1097,false⟩))))) else
    (if v < 76894 then
    (if v < 76883 then (.bank (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) (.input ⟨294,false⟩)) else (.xor (.input ⟨1134,true⟩) (.input ⟨1191,true⟩))) else
    (if v < 77104 then (.xor (.input ⟨1402,true⟩) (.input ⟨1421,false⟩)) else
    (if v < 77108 then (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.xor (.input ⟨1349,true⟩) (.input ⟨24,true⟩)) (.input ⟨300,false⟩)) else (.xor (.input ⟨1240,true⟩) (.input ⟨1297,true⟩)))))))

private def part17 (v : Nat) : E :=
  if v < 77225 then
    (if v < 77159 then
    (if v < 77125 then
    (if v < 77123 then
    (if v < 77119 then (.xor (.input ⟨1451,true⟩) (.input ⟨1529,false⟩)) else (.xor (.input ⟨1508,true⟩) (.input ⟨1529,false⟩))) else
    (if v < 77124 then (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.xor (.input ⟨1552,true⟩) (.input ⟨26,true⟩)) (.input ⟨302,false⟩)) else (.bank (.neg (.xor (.input ⟨1552,true⟩) (.input ⟨94,true⟩))) (.neg (.xor (.input ⟨1237,true⟩) (.input ⟨91,true⟩))) (.input ⟨904,true⟩)))) else
    (if v < 77127 then
    (if v < 77126 then (.xor (.input ⟨1241,true⟩) (.input ⟨1298,true⟩)) else (.xor (.input ⟨1556,true⟩) (.input ⟨1613,true⟩))) else
    (if v < 77129 then (.conj (.xor (.input ⟨1241,true⟩) (.input ⟨1298,true⟩)) (.xor (.input ⟨1556,true⟩) (.input ⟨1613,true⟩))) else
    (if v < 77136 then (.xor (.neg (.xor (.input ⟨1237,true⟩) (.input ⟨1552,true⟩))) (.input ⟨119,true⟩)) else (.xor (.input ⟨1613,true⟩) (.input ⟨1634,false⟩)))))) else
    (if v < 77216 then
    (if v < 77170 then
    (if v < 77160 then (.xor (.input ⟨1243,true⟩) (.input ⟨1300,true⟩)) else (.xor (.input ⟨1766,true⟩) (.input ⟨1823,true⟩))) else
    (if v < 77173 then (.bank (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.input ⟨300,false⟩)) else (.bank (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.neg (.xor (.input ⟨1244,true⟩) (.input ⟨122,false⟩))) (.input ⟨1929,true⟩)))) else
    (if v < 77218 then
    (if v < 77217 then (.bank (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨304,false⟩)) else (.xor (.input ⟨1243,true⟩) (.input ⟨1322,false⟩))) else
    (if v < 77220 then (.conj (.xor (.input ⟨1243,true⟩) (.input ⟨1322,false⟩)) (.xor (.input ⟨1766,true⟩) (.input ⟨1823,true⟩))) else
    (if v < 77224 then (.xor (.neg (.xor (.input ⟨1244,true⟩) (.input ⟨1762,true⟩))) (.input ⟨121,true⟩)) else (.conj (.xor (.input ⟨1243,true⟩) (.input ⟨1322,false⟩)) (.input ⟨1823,true⟩))))))) else
    (if v < 77241 then
    (if v < 77236 then
    (if v < 77231 then
    (if v < 77227 then (.xor (.input ⟨1244,true⟩) (.input ⟨121,true⟩)) else (.bank (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))) (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.input ⟨1929,true⟩))) else
    (if v < 77235 then (.xor (.input ⟨1297,true⟩) (.input ⟨1316,false⟩)) else (.bank (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.input ⟨1930,true⟩)))) else
    (if v < 77238 then
    (if v < 77237 then (.conj (.xor (.input ⟨1297,true⟩) (.input ⟨1316,false⟩)) (.xor (.input ⟨1451,true⟩) (.input ⟨1529,false⟩))) else (.xor (.input ⟨1301,true⟩) (.input ⟨1454,true⟩))) else
    (if v < 77239 then (.xor (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨1454,true⟩))) (.input ⟨118,true⟩)) else
    (if v < 77240 then (.bank (.xor (.input ⟨1301,true⟩) (.input ⟨91,true⟩)) (.xor (.input ⟨1511,true⟩) (.input ⟨93,true⟩)) (.input ⟨903,false⟩)) else (.bank (.neg (.xor (.input ⟨1511,true⟩) (.input ⟨129,false⟩))) (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.input ⟨1930,true⟩)))))) else
    (if v < 77255 then
    (if v < 77245 then
    (if v < 77243 then (.conj (.xor (.input ⟨1297,true⟩) (.input ⟨1316,false⟩)) (.xor (.input ⟨1508,true⟩) (.input ⟨1529,false⟩))) else (.xor (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨1511,true⟩))) (.input ⟨118,true⟩))) else
    (if v < 77253 then (.xor (.input ⟨1298,true⟩) (.input ⟨1319,false⟩)) else
    (if v < 77254 then (.bank (.xor (.input ⟨1301,true⟩) (.input ⟨91,true⟩)) (.xor (.input ⟨1616,true⟩) (.input ⟨94,true⟩)) (.input ⟨904,false⟩)) else (.bank (.neg (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩))) (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.input ⟨1931,true⟩))))) else
    (if v < 77284 then
    (if v < 77257 then (.conj (.xor (.input ⟨1298,true⟩) (.input ⟨1319,false⟩)) (.xor (.input ⟨1613,true⟩) (.input ⟨1634,false⟩))) else (.xor (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨1616,true⟩))) (.input ⟨119,true⟩))) else
    (if v < 77289 then (.bank (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.xor (.input ⟨1454,true⟩) (.input ⟨25,true⟩)) (.input ⟨305,false⟩)) else
    (if v < 77316 then (.xor (.input ⟨1557,true⟩) (.input ⟨1614,true⟩)) else (.xor (.input ⟨1719,true⟩) (.input ⟨1741,false⟩)))))))

private def part18 (v : Nat) : E :=
  if v < 77367 then
    (if v < 77332 then
    (if v < 77324 then
    (if v < 77322 then
    (if v < 77321 then (.bank (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨308,false⟩)) else (.bank (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩))) (.input ⟨910,true⟩))) else
    (if v < 77323 then (.xor (.input ⟨1348,true⟩) (.input ⟨1405,true⟩)) else (.xor (.input ⟨1767,true⟩) (.input ⟨1824,true⟩)))) else
    (if v < 77326 then
    (if v < 77325 then (.conj (.xor (.input ⟨1348,true⟩) (.input ⟨1405,true⟩)) (.xor (.input ⟨1767,true⟩) (.input ⟨1824,true⟩))) else (.xor (.input ⟨1342,true⟩) (.input ⟨1762,true⟩))) else
    (if v < 77330 then (.xor (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨1762,true⟩))) (.input ⟨125,true⟩)) else
    (if v < 77331 then (.bank (.neg (.input ⟨96,true⟩)) (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩))) (.input ⟨910,true⟩)) else (.conj (.xor (.input ⟨1348,true⟩) (.input ⟨1405,true⟩)) (.input ⟨1824,true⟩)))))) else
    (if v < 77361 then
    (if v < 77336 then
    (if v < 77333 then (.xor (.input ⟨1342,true⟩) (.input ⟨125,true⟩)) else (.bank (.xor (.input ⟨1349,true⟩) (.input ⟨24,true⟩)) (.xor (.input ⟨1447,true⟩) (.input ⟨25,true⟩)) (.input ⟨305,false⟩))) else
    (if v < 77352 then (.bank (.neg (.xor (.input ⟨1511,true⟩) (.input ⟨129,false⟩))) (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))) (.input ⟨1933,true⟩)) else (.xor (.input ⟨1347,true⟩) (.input ⟨1426,false⟩)))) else
    (if v < 77364 then
    (if v < 77362 then (.bank (.neg (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))) (.input ⟨1935,true⟩)) else (.conj (.xor (.input ⟨1347,true⟩) (.input ⟨1426,false⟩)) (.xor (.input ⟨1719,true⟩) (.input ⟨1741,false⟩)))) else
    (if v < 77365 then (.xor (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨1721,true⟩))) (.input ⟨124,true⟩)) else
    (if v < 77366 then (.bank (.xor (.input ⟨1349,true⟩) (.input ⟨24,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨308,false⟩)) else (.xor (.input ⟨1348,true⟩) (.input ⟨1427,false⟩))))))) else
    (if v < 77469 then
    (if v < 77376 then
    (if v < 77373 then
    (if v < 77369 then (.conj (.xor (.input ⟨1348,true⟩) (.input ⟨1427,false⟩)) (.xor (.input ⟨1767,true⟩) (.input ⟨1824,true⟩))) else (.xor (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨1762,true⟩))) (.input ⟨125,true⟩))) else
    (if v < 77374 then (.conj (.xor (.input ⟨1348,true⟩) (.input ⟨1427,false⟩)) (.input ⟨1824,true⟩)) else (.xor (.input ⟨1349,true⟩) (.input ⟨125,true⟩)))) else
    (if v < 77378 then
    (if v < 77377 then (.bank (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.input ⟨1933,true⟩)) else (.bank (.xor (.input ⟨1406,true⟩) (.input ⟨92,true⟩)) (.xor (.input ⟨1511,true⟩) (.input ⟨93,true⟩)) (.input ⟨907,false⟩))) else
    (if v < 77441 then (.bank (.neg (.xor (.input ⟨1511,true⟩) (.input ⟨129,false⟩))) (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.input ⟨1933,true⟩)) else
    (if v < 77454 then (.xor (.input ⟨1768,true⟩) (.input ⟨1825,true⟩)) else (.bank (.neg (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩))) (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.input ⟨1936,true⟩)))))) else
    (if v < 77478 then
    (if v < 77471 then
    (if v < 77470 then (.bank (.xor (.input ⟨1454,true⟩) (.input ⟨25,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨311,false⟩)) else (.xor (.input ⟨1453,true⟩) (.input ⟨1532,false⟩))) else
    (if v < 77473 then (.conj (.xor (.input ⟨1453,true⟩) (.input ⟨1532,false⟩)) (.xor (.input ⟨1768,true⟩) (.input ⟨1825,true⟩))) else
    (if v < 77477 then (.xor (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨1762,true⟩))) (.input ⟨128,true⟩)) else (.conj (.xor (.input ⟨1453,true⟩) (.input ⟨1532,false⟩)) (.input ⟨1825,true⟩))))) else
    (if v < 77507 then
    (if v < 77480 then (.xor (.input ⟨1454,true⟩) (.input ⟨128,true⟩)) else (.bank (.neg (.xor (.input ⟨1559,true⟩) (.input ⟨131,false⟩))) (.neg (.xor (.input ⟨1511,true⟩) (.input ⟨129,false⟩))) (.input ⟨1936,true⟩))) else
    (if v < 77508 then (.bank (.xor (.input ⟨1552,true⟩) (.input ⟨26,true⟩)) (.xor (.input ⟨1657,true⟩) (.input ⟨27,true⟩)) (.input ⟨312,false⟩)) else
    (if v < 77511 then (.bank (.neg (.xor (.input ⟨1657,true⟩) (.input ⟨95,true⟩))) (.neg (.xor (.input ⟨1552,true⟩) (.input ⟨94,true⟩))) (.input ⟨914,true⟩)) else (.bank (.xor (.input ⟨1552,true⟩) (.input ⟨26,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨313,false⟩)))))))

private def part19 (v : Nat) : E :=
  if v < 77574 then
    (if v < 77530 then
    (if v < 77517 then
    (if v < 77514 then
    (if v < 77513 then (.bank (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.neg (.xor (.input ⟨1552,true⟩) (.input ⟨94,true⟩))) (.input ⟨915,true⟩)) else (.xor (.input ⟨1558,true⟩) (.input ⟨1615,true⟩))) else
    (if v < 77515 then (.xor (.input ⟨1769,true⟩) (.input ⟨1826,true⟩)) else (.conj (.xor (.input ⟨1558,true⟩) (.input ⟨1615,true⟩)) (.xor (.input ⟨1769,true⟩) (.input ⟨1826,true⟩))))) else
    (if v < 77527 then
    (if v < 77524 then (.xor (.neg (.xor (.input ⟨1552,true⟩) (.input ⟨1762,true⟩))) (.input ⟨130,true⟩)) else (.bank (.xor (.input ⟨1559,true⟩) (.input ⟨26,true⟩)) (.xor (.input ⟨1657,true⟩) (.input ⟨27,true⟩)) (.input ⟨312,false⟩))) else
    (if v < 77528 then (.bank (.neg (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) (.neg (.xor (.input ⟨1559,true⟩) (.input ⟨131,false⟩))) (.input ⟨1938,true⟩)) else
    (if v < 77529 then (.bank (.xor (.input ⟨1559,true⟩) (.input ⟨26,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨313,false⟩)) else (.xor (.input ⟨1558,true⟩) (.input ⟨1637,false⟩)))))) else
    (if v < 77556 then
    (if v < 77536 then
    (if v < 77532 then (.conj (.xor (.input ⟨1558,true⟩) (.input ⟨1637,false⟩)) (.xor (.input ⟨1769,true⟩) (.input ⟨1826,true⟩))) else (.xor (.neg (.xor (.input ⟨1559,true⟩) (.input ⟨1762,true⟩))) (.input ⟨130,true⟩))) else
    (if v < 77537 then (.conj (.xor (.input ⟨1558,true⟩) (.input ⟨1637,false⟩)) (.input ⟨1826,true⟩)) else
    (if v < 77538 then (.xor (.input ⟨1559,true⟩) (.input ⟨130,true⟩)) else (.bank (.xor (.input ⟨1616,true⟩) (.input ⟨94,true⟩)) (.neg (.xor (.input ⟨1657,true⟩) (.input ⟨95,true⟩))) (.input ⟨914,false⟩))))) else
    (if v < 77560 then
    (if v < 77558 then (.bank (.xor (.input ⟨1664,true⟩) (.input ⟨27,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨314,false⟩)) else (.bank (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨916,false⟩))) else
    (if v < 77561 then (.side true 0 1 2 0) else
    (if v < 77563 then (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.input ⟨32,false⟩) (.input ⟨826,false⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.input ⟨88,true⟩) (.input ⟨830,false⟩))))))) else
    (if v < 77635 then
    (if v < 77581 then
    (if v < 77577 then
    (if v < 77575 then (.side true 0 1 2 4) else (.xor (.input ⟨187,true⟩) (.input ⟨1,true⟩))) else
    (if v < 77578 then (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.neg (.input ⟨44,false⟩)) (.input ⟨827,false⟩)) else (.conj (.xor (.input ⟨136,false⟩) (.input ⟨145,false⟩)) (.input ⟨409,false⟩)))) else
    (if v < 77586 then
    (if v < 77585 then (.xor (.input ⟨187,true⟩) (.input ⟨2,true⟩)) else (.bank (.input ⟨66,false⟩) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1850,true⟩))) else
    (if v < 77633 then (.conj (.xor (.input ⟨148,false⟩) (.input ⟨157,false⟩)) (.input ⟨524,true⟩)) else
    (if v < 77634 then (.side true 0 1 2 10) else (.xor (.input ⟨187,true⟩) (.input ⟨7,true⟩)))))) else
    (if v < 77648 then
    (if v < 77641 then
    (if v < 77640 then (.conj (.xor (.input ⟨180,true⟩) (.input ⟨202,false⟩)) (.input ⟨1113,false⟩)) else (.xor (.input ⟨187,true⟩) (.input ⟨8,true⟩))) else
    (if v < 77646 then (.conj (.xor (.input ⟨181,true⟩) (.input ⟨208,false⟩)) (.input ⟨1218,true⟩)) else
    (if v < 77647 then (.side true 0 1 2 11) else (.xor (.input ⟨187,true⟩) (.input ⟨8,true⟩))))) else
    (if v < 77650 then
    (if v < 77649 then (.conj (.xor (.input ⟨181,true⟩) (.input ⟨208,false⟩)) (.input ⟨1218,false⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.neg (.input ⟨91,true⟩)) (.input ⟨833,false⟩))) else
    (if v < 77651 then (.conj (.xor (.input ⟨181,true⟩) (.input ⟨208,false⟩)) (.input ⟨1224,false⟩)) else
    (if v < 77652 then (.bank (.neg (.input ⟨122,false⟩)) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1856,true⟩)) else (.conj (.xor (.input ⟨181,true⟩) (.input ⟨208,false⟩)) (.input ⟨1231,false⟩)))))))

private def part20 (v : Nat) : E :=
  if v < 77671 then
    (if v < 77662 then
    (if v < 77657 then
    (if v < 77655 then
    (if v < 77654 then (.xor (.input ⟨187,true⟩) (.input ⟨9,true⟩)) else (.conj (.xor (.input ⟨182,true⟩) (.input ⟨213,false⟩)) (.input ⟨1323,true⟩))) else
    (if v < 77656 then (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.input ⟨92,true⟩) (.input ⟨834,false⟩)) else (.conj (.xor (.input ⟨182,true⟩) (.input ⟨213,false⟩)) (.input ⟨1329,true⟩)))) else
    (if v < 77659 then
    (if v < 77658 then (.bank (.input ⟨126,false⟩) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1857,true⟩)) else (.conj (.xor (.input ⟨182,true⟩) (.input ⟨213,false⟩)) (.input ⟨1336,true⟩))) else
    (if v < 77660 then (.side true 0 1 2 12) else
    (if v < 77661 then (.xor (.input ⟨187,true⟩) (.input ⟨9,true⟩)) else (.conj (.xor (.input ⟨182,true⟩) (.input ⟨213,false⟩)) (.input ⟨1323,false⟩)))))) else
    (if v < 77666 then
    (if v < 77664 then
    (if v < 77663 then (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.neg (.input ⟨92,true⟩)) (.input ⟨834,false⟩)) else (.conj (.xor (.input ⟨182,true⟩) (.input ⟨213,false⟩)) (.input ⟨1329,false⟩))) else
    (if v < 77665 then (.bank (.neg (.input ⟨126,false⟩)) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1857,true⟩)) else (.conj (.xor (.input ⟨182,true⟩) (.input ⟨213,false⟩)) (.input ⟨1336,false⟩)))) else
    (if v < 77668 then
    (if v < 77667 then (.xor (.input ⟨187,true⟩) (.input ⟨10,true⟩)) else (.conj (.xor (.input ⟨183,true⟩) (.input ⟨217,false⟩)) (.input ⟨1428,true⟩))) else
    (if v < 77669 then (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.input ⟨93,true⟩) (.input ⟨835,false⟩)) else
    (if v < 77670 then (.conj (.xor (.input ⟨183,true⟩) (.input ⟨217,false⟩)) (.input ⟨1434,true⟩)) else (.bank (.input ⟨129,false⟩) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1858,true⟩))))))) else
    (if v < 77758 then
    (if v < 77733 then
    (if v < 77729 then
    (if v < 77727 then (.conj (.xor (.input ⟨183,true⟩) (.input ⟨217,false⟩)) (.input ⟨1441,true⟩)) else (.side true 0 0 1 5)) else
    (if v < 77730 then (.bank (.neg (.input ⟨56,false⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨828,true⟩)) else (.conj (.input ⟨148,false⟩) (.input ⟨514,false⟩)))) else
    (if v < 77743 then
    (if v < 77734 then (.bank (.input ⟨67,false⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨829,true⟩)) else (.conj (.input ⟨159,false⟩) (.input ⟨619,true⟩))) else
    (if v < 77746 then (.side true 0 0 1 8) else
    (if v < 77747 then (.bank (.input ⟨89,true⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨831,true⟩)) else (.conj (.input ⟨179,true⟩) (.input ⟨1014,true⟩)))))) else
    (if v < 77763 then
    (if v < 77760 then
    (if v < 77759 then (.side true 0 0 1 10) else (.conj (.input ⟨180,true⟩) (.input ⟨1113,false⟩))) else
    (if v < 77761 then (.bank (.neg (.input ⟨90,true⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨832,true⟩)) else
    (if v < 77762 then (.conj (.input ⟨180,true⟩) (.input ⟨1119,false⟩)) else (.conj (.input ⟨180,true⟩) (.input ⟨1126,false⟩))))) else
    (if v < 77765 then
    (if v < 77764 then (.conj (.input ⟨181,true⟩) (.input ⟨1218,true⟩)) else (.bank (.input ⟨91,true⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨833,true⟩))) else
    (if v < 77766 then (.conj (.input ⟨181,true⟩) (.input ⟨1224,true⟩)) else
    (if v < 77767 then (.conj (.input ⟨181,true⟩) (.input ⟨1231,true⟩)) else (.side true 0 0 1 11))))))

private def part21 (v : Nat) : E :=
  if v < 77788 then
    (if v < 77777 then
    (if v < 77772 then
    (if v < 77770 then
    (if v < 77769 then (.conj (.input ⟨181,true⟩) (.input ⟨1218,false⟩)) else (.bank (.neg (.input ⟨91,true⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨833,true⟩))) else
    (if v < 77771 then (.conj (.input ⟨181,true⟩) (.input ⟨1224,false⟩)) else (.conj (.input ⟨181,true⟩) (.input ⟨1231,false⟩)))) else
    (if v < 77774 then
    (if v < 77773 then (.conj (.input ⟨182,true⟩) (.input ⟨1323,true⟩)) else (.bank (.input ⟨92,true⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨834,true⟩))) else
    (if v < 77775 then (.conj (.input ⟨182,true⟩) (.input ⟨1329,true⟩)) else
    (if v < 77776 then (.conj (.input ⟨182,true⟩) (.input ⟨1336,true⟩)) else (.side true 0 0 1 12))))) else
    (if v < 77783 then
    (if v < 77779 then
    (if v < 77778 then (.conj (.input ⟨182,true⟩) (.input ⟨1323,false⟩)) else (.bank (.neg (.input ⟨92,true⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨834,true⟩))) else
    (if v < 77781 then (.conj (.input ⟨182,true⟩) (.input ⟨1329,false⟩)) else
    (if v < 77782 then (.conj (.input ⟨183,true⟩) (.input ⟨1428,true⟩)) else (.bank (.input ⟨93,true⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨835,true⟩))))) else
    (if v < 77785 then
    (if v < 77784 then (.conj (.input ⟨183,true⟩) (.input ⟨1434,true⟩)) else (.conj (.input ⟨183,true⟩) (.input ⟨1441,true⟩))) else
    (if v < 77786 then (.side true 0 0 1 13) else
    (if v < 77787 then (.conj (.input ⟨183,true⟩) (.input ⟨1428,false⟩)) else (.bank (.neg (.input ⟨93,true⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨835,true⟩))))))) else
    (if v < 77962 then
    (if v < 77792 then
    (if v < 77790 then
    (if v < 77789 then (.conj (.input ⟨183,true⟩) (.input ⟨1434,false⟩)) else (.conj (.input ⟨183,true⟩) (.input ⟨1441,false⟩))) else
    (if v < 77791 then (.conj (.input ⟨184,true⟩) (.input ⟨1533,true⟩)) else (.bank (.input ⟨94,true⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨836,true⟩)))) else
    (if v < 77923 then
    (if v < 77920 then (.conj (.input ⟨184,true⟩) (.input ⟨1539,true⟩)) else (.side true 2 0 1 4)) else
    (if v < 77924 then (.xor (.input ⟨318,true⟩) (.input ⟨29,true⟩)) else
    (if v < 77925 then (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.input ⟨17,true⟩) (.input ⟨225,false⟩)) else (.conj (.xor (.input ⟨315,true⟩) (.input ⟨330,false⟩)) (.input ⟨525,false⟩)))))) else
    (if v < 77971 then
    (if v < 77968 then
    (if v < 77963 then (.side true 2 0 1 9) else (.xor (.input ⟨318,true⟩) (.input ⟨33,true⟩))) else
    (if v < 77969 then (.conj (.xor (.input ⟨319,true⟩) (.input ⟨361,true⟩)) (.input ⟨1046,false⟩)) else
    (if v < 77970 then (.xor (.input ⟨318,true⟩) (.input ⟨34,true⟩)) else (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.input ⟨22,true⟩) (.input ⟨230,false⟩))))) else
    (if v < 78242 then
    (if v < 78241 then (.conj (.xor (.input ⟨320,true⟩) (.input ⟨362,true⟩)) (.input ⟨1127,false⟩)) else (.side true 2 1 2 9)) else
    (if v < 78246 then (.xor (.input ⟨369,true⟩) (.input ⟨33,true⟩)) else
    (if v < 78247 then (.bank (.neg (.input ⟨111,false⟩)) (.neg (.xor (.input ⟨369,true⟩) (.input ⟨41,false⟩))) (.input ⟨1866,true⟩)) else (.conj (.xor (.input ⟨361,true⟩) (.input ⟨377,false⟩)) (.input ⟨1046,false⟩)))))))

private def part22 (v : Nat) : E :=
  if v < 78707 then
    (if v < 78344 then
    (if v < 78272 then
    (if v < 78267 then
    (if v < 78249 then (.xor (.input ⟨369,true⟩) (.input ⟨34,true⟩)) else (.conj (.xor (.input ⟨362,true⟩) (.input ⟨384,false⟩)) (.input ⟨1127,false⟩))) else
    (if v < 78268 then (.side true 2 1 2 11) else (.xor (.input ⟨369,true⟩) (.input ⟨35,true⟩)))) else
    (if v < 78274 then
    (if v < 78273 then (.bank (.neg (.input ⟨122,false⟩)) (.neg (.xor (.input ⟨369,true⟩) (.input ⟨41,false⟩))) (.input ⟨1868,true⟩)) else (.conj (.xor (.input ⟨363,true⟩) (.input ⟨390,false⟩)) (.input ⟨1256,false⟩))) else
    (if v < 78275 then (.xor (.input ⟨369,true⟩) (.input ⟨36,true⟩)) else
    (if v < 78343 then (.conj (.xor (.input ⟨364,true⟩) (.input ⟨395,false⟩)) (.input ⟨1337,false⟩)) else (.side true 3 0 1 3))))) else
    (if v < 78489 then
    (if v < 78347 then
    (if v < 78346 then (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.neg (.input ⟨15,true⟩)) (.input ⟨224,true⟩)) else (.side true 3 0 1 4)) else
    (if v < 78488 then (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.input ⟨17,true⟩) (.input ⟨237,false⟩)) else (.side true 3 0 2 4))) else
    (if v < 78629 then
    (if v < 78628 then (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.input ⟨17,true⟩) (.input ⟨237,false⟩)) else (.side true 3 1 2 3)) else
    (if v < 78631 then (.bank (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩)) (.neg (.input ⟨32,false⟩)) (.input ⟨839,true⟩)) else
    (if v < 78706 then (.side true 3 1 2 4) else (.side true 3 1 2 12)))))) else
    (if v < 78889 then
    (if v < 78785 then
    (if v < 78712 then
    (if v < 78711 then (.xor (.input ⟨465,true⟩) (.input ⟨49,true⟩)) else (.bank (.neg (.input ⟨126,false⟩)) (.neg (.xor (.input ⟨465,true⟩) (.input ⟨54,false⟩))) (.input ⟨1880,true⟩))) else
    (if v < 78782 then (.conj (.xor (.input ⟨460,true⟩) (.input ⟨500,false⟩)) (.input ⟨1372,false⟩)) else (.side true 4 0 1 4))) else
    (if v < 78886 then
    (if v < 78787 then (.side true 4 0 1 5) else (.bank (.input ⟨67,false⟩) (.neg (.xor (.input ⟨527,true⟩) (.input ⟨56,false⟩))) (.input ⟨862,true⟩))) else
    (if v < 78887 then (.side true 4 0 1 15) else
    (if v < 78888 then (.xor (.input ⟨527,true⟩) (.input ⟨64,true⟩)) else (.bank (.xor (.input ⟨527,true⟩) (.input ⟨17,true⟩)) (.neg (.input ⟨27,true⟩)) (.input ⟨258,false⟩)))))) else
    (if v < 79040 then
    (if v < 78894 then
    (if v < 78893 then (.conj (.xor (.input ⟨535,true⟩) (.input ⟨568,true⟩)) (.input ⟨1654,true⟩)) else (.xor (.input ⟨527,true⟩) (.input ⟨65,true⟩))) else
    (if v < 78895 then (.bank (.xor (.input ⟨527,true⟩) (.input ⟨17,true⟩)) (.input ⟨28,true⟩) (.input ⟨259,false⟩)) else
    (if v < 78924 then (.conj (.xor (.input ⟨536,true⟩) (.input ⟨569,true⟩)) (.input ⟨1759,false⟩)) else (.side true 4 0 2 4)))) else
    (if v < 79044 then
    (if v < 79041 then (.side true 4 1 2 0) else (.xor (.input ⟨570,true⟩) (.input ⟨2,false⟩))) else
    (if v < 79045 then (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩))) (.input ⟨1850,false⟩)) else
    (if v < 79046 then (.conj (.xor (.input ⟨514,false⟩) (.input ⟨524,false⟩)) (.input ⟨157,true⟩)) else (.xor (.input ⟨570,true⟩) (.input ⟨29,false⟩)))))))

private def part23 (v : Nat) : E :=
  if v < 79279 then
    (if v < 79247 then
    (if v < 79239 then
    (if v < 79067 then
    (if v < 79051 then (.bank (.input ⟨41,false⟩) (.neg (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩))) (.input ⟨1862,false⟩)) else (.conj (.xor (.input ⟨539,false⟩) (.input ⟨549,false⟩)) (.input ⟨339,true⟩))) else
    (if v < 79068 then (.side true 4 1 2 4) else (.bank (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) (.neg (.input ⟨44,false⟩)) (.input ⟨851,true⟩)))) else
    (if v < 79243 then
    (if v < 79240 then (.side true 5 0 1 9) else (.xor (.input ⟨632,true⟩) (.input ⟨69,true⟩))) else
    (if v < 79244 then (.bank (.neg (.input ⟨89,true⟩)) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨873,true⟩)) else
    (if v < 79246 then (.conj (.xor (.input ⟨634,true⟩) (.input ⟨667,true⟩)) (.input ⟨1069,false⟩)) else (.xor (.input ⟨632,true⟩) (.input ⟨70,true⟩)))))) else
    (if v < 79270 then
    (if v < 79265 then
    (if v < 79248 then (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.input ⟨22,true⟩) (.input ⟨263,false⟩)) else (.conj (.xor (.input ⟨635,true⟩) (.input ⟨668,true⟩)) (.input ⟨1130,false⟩))) else
    (if v < 79266 then (.side true 5 0 1 11) else
    (if v < 79269 then (.xor (.input ⟨632,true⟩) (.input ⟨71,true⟩)) else (.bank (.neg (.input ⟨91,true⟩)) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨875,true⟩))))) else
    (if v < 79273 then
    (if v < 79272 then (.conj (.xor (.input ⟨636,true⟩) (.input ⟨669,true⟩)) (.input ⟨1279,false⟩)) else (.xor (.input ⟨632,true⟩) (.input ⟨72,true⟩))) else
    (if v < 79274 then (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.input ⟨24,true⟩) (.input ⟨265,false⟩)) else
    (if v < 79278 then (.conj (.xor (.input ⟨637,true⟩) (.input ⟨670,true⟩)) (.input ⟨1340,false⟩)) else (.side true 5 0 1 12)))))) else
    (if v < 79306 then
    (if v < 79288 then
    (if v < 79281 then
    (if v < 79280 then (.xor (.input ⟨632,true⟩) (.input ⟨72,true⟩)) else (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨265,false⟩))) else
    (if v < 79285 then (.conj (.xor (.input ⟨637,true⟩) (.input ⟨670,true⟩)) (.input ⟨1340,true⟩)) else (.xor (.input ⟨632,true⟩) (.input ⟨73,true⟩)))) else
    (if v < 79290 then
    (if v < 79289 then (.bank (.input ⟨93,true⟩) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨877,true⟩)) else (.conj (.xor (.input ⟨638,true⟩) (.input ⟨671,true⟩)) (.input ⟨1489,true⟩))) else
    (if v < 79304 then (.conj (.xor (.input ⟨638,true⟩) (.input ⟨671,true⟩)) (.input ⟨1496,true⟩)) else
    (if v < 79305 then (.side true 5 0 1 14) else (.xor (.input ⟨632,true⟩) (.input ⟨74,true⟩)))))) else
    (if v < 79317 then
    (if v < 79311 then
    (if v < 79307 then (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.neg (.input ⟨26,true⟩)) (.input ⟨267,false⟩)) else (.conj (.xor (.input ⟨639,true⟩) (.input ⟨672,true⟩)) (.input ⟨1550,true⟩))) else
    (if v < 79314 then (.xor (.input ⟨632,true⟩) (.input ⟨75,true⟩)) else
    (if v < 79315 then (.bank (.input ⟨95,true⟩) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨879,true⟩)) else (.conj (.xor (.input ⟨640,true⟩) (.input ⟨673,true⟩)) (.input ⟨1699,true⟩))))) else
    (if v < 79319 then
    (if v < 79318 then (.side true 5 0 1 15) else (.xor (.input ⟨632,true⟩) (.input ⟨75,true⟩))) else
    (if v < 79320 then (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.neg (.input ⟨27,true⟩)) (.input ⟨268,false⟩)) else
    (if v < 79476 then (.conj (.xor (.input ⟨640,true⟩) (.input ⟨673,true⟩)) (.input ⟨1655,true⟩)) else (.side true 5 1 2 0))))))

private def part24 (v : Nat) : E :=
  if v < 79742 then
    (if v < 79559 then
    (if v < 79486 then
    (if v < 79481 then
    (if v < 79480 then (.xor (.input ⟨675,true⟩) (.input ⟨3,false⟩)) else (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.input ⟨1851,false⟩))) else
    (if v < 79482 then (.conj (.xor (.input ⟨619,false⟩) (.input ⟨629,false⟩)) (.input ⟨168,true⟩)) else (.xor (.input ⟨675,true⟩) (.input ⟨30,false⟩)))) else
    (if v < 79547 then
    (if v < 79487 then (.bank (.input ⟨41,false⟩) (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.input ⟨1863,false⟩)) else (.conj (.xor (.input ⟨644,false⟩) (.input ⟨654,false⟩)) (.input ⟨350,true⟩))) else
    (if v < 79554 then (.side true 5 1 2 10) else
    (if v < 79558 then (.xor (.input ⟨675,true⟩) (.input ⟨71,true⟩)) else (.bank (.input ⟨122,false⟩) (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.input ⟨1898,true⟩)))))) else
    (if v < 79733 then
    (if v < 79731 then
    (if v < 79730 then (.conj (.xor (.input ⟨669,true⟩) (.input ⟨705,false⟩)) (.input ⟨1286,true⟩)) else (.side true 6 0 2 12)) else
    (if v < 79732 then (.xor (.input ⟨747,true⟩) (.input ⟨82,true⟩)) else (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨274,false⟩)))) else
    (if v < 79736 then
    (if v < 79735 then (.conj (.xor (.input ⟨742,true⟩) (.input ⟨815,false⟩)) (.input ⟨1341,true⟩)) else (.bank (.neg (.input ⟨126,false⟩)) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1907,true⟩))) else
    (if v < 79737 then (.conj (.xor (.input ⟨742,true⟩) (.input ⟨815,false⟩)) (.input ⟨1399,false⟩)) else
    (if v < 79741 then (.xor (.input ⟨747,true⟩) (.input ⟨83,true⟩)) else (.bank (.input ⟨129,false⟩) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1908,true⟩))))))) else
    (if v < 79757 then
    (if v < 79746 then
    (if v < 79744 then
    (if v < 79743 then (.conj (.xor (.input ⟨743,true⟩) (.input ⟨819,false⟩)) (.input ⟨1504,true⟩)) else (.side true 6 0 2 13)) else
    (if v < 79745 then (.xor (.input ⟨747,true⟩) (.input ⟨83,true⟩)) else (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.neg (.input ⟨25,true⟩)) (.input ⟨275,false⟩)))) else
    (if v < 79751 then
    (if v < 79750 then (.conj (.xor (.input ⟨743,true⟩) (.input ⟨819,false⟩)) (.input ⟨1446,true⟩)) else (.xor (.input ⟨747,true⟩) (.input ⟨84,true⟩))) else
    (if v < 79752 then (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.input ⟨26,true⟩) (.input ⟨276,false⟩)) else
    (if v < 79756 then (.conj (.xor (.input ⟨744,true⟩) (.input ⟨822,false⟩)) (.input ⟨1551,false⟩)) else (.side true 6 0 2 14))))) else
    (if v < 79768 then
    (if v < 79762 then
    (if v < 79761 then (.xor (.input ⟨747,true⟩) (.input ⟨84,true⟩)) else (.bank (.neg (.input ⟨131,false⟩)) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1909,true⟩))) else
    (if v < 79763 then (.conj (.xor (.input ⟨744,true⟩) (.input ⟨822,false⟩)) (.input ⟨1609,false⟩)) else
    (if v < 79767 then (.xor (.input ⟨747,true⟩) (.input ⟨85,true⟩)) else (.bank (.input ⟨132,false⟩) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1910,true⟩))))) else
    (if v < 79890 then
    (if v < 79888 then (.conj (.xor (.input ⟨745,true⟩) (.input ⟨824,false⟩)) (.input ⟨1714,true⟩)) else (.side true 6 1 2 0)) else
    (if v < 79891 then (.bank (.input ⟨14,false⟩) (.neg (.input ⟨87,false⟩)) (.input ⟨1852,false⟩)) else
    (if v < 79894 then (.conj (.input ⟨734,false⟩) (.input ⟨178,true⟩)) else (.bank (.input ⟨41,false⟩) (.neg (.input ⟨87,false⟩)) (.input ⟨1864,false⟩)))))))

private def part25 (v : Nat) : E :=
  if v < 79962 then
    (if v < 79935 then
    (if v < 79920 then
    (if v < 79914 then
    (if v < 79909 then (.conj (.input ⟨759,false⟩) (.input ⟨360,true⟩)) else (.side true 6 1 2 4)) else
    (if v < 79918 then (.conj (.input ⟨780,false⟩) (.input ⟨526,false⟩)) else (.side true 6 1 2 5))) else
    (if v < 79926 then
    (if v < 79923 then (.conj (.input ⟨780,false⟩) (.input ⟨550,false⟩)) else (.bank (.input ⟨77,false⟩) (.neg (.input ⟨87,false⟩)) (.input ⟨1894,false⟩))) else
    (if v < 79927 then (.side true 6 1 2 8) else
    (if v < 79931 then (.conj (.input ⟨789,false⟩) (.input ⟨920,true⟩)) else (.conj (.input ⟨797,false⟩) (.input ⟨1026,false⟩)))))) else
    (if v < 79954 then
    (if v < 79943 then
    (if v < 79942 then (.side true 6 1 2 9) else (.bank (.input ⟨117,false⟩) (.neg (.input ⟨87,false⟩)) (.input ⟨1905,true⟩))) else
    (if v < 79953 then (.conj (.input ⟨804,false⟩) (.input ⟨1189,true⟩)) else (.side true 6 1 2 11))) else
    (if v < 79957 then
    (if v < 79956 then (.conj (.input ⟨810,false⟩) (.input ⟨1236,true⟩)) else (.bank (.neg (.input ⟨122,false⟩)) (.neg (.input ⟨87,false⟩)) (.input ⟨1906,true⟩))) else
    (if v < 79958 then (.conj (.input ⟨810,false⟩) (.input ⟨1294,false⟩)) else
    (if v < 79959 then (.conj (.input ⟨815,false⟩) (.input ⟨1341,false⟩)) else (.conj (.input ⟨815,false⟩) (.input ⟨1392,true⟩))))))) else
    (if v < 80046 then
    (if v < 79969 then
    (if v < 79965 then
    (if v < 79964 then (.side true 6 1 2 12) else (.conj (.input ⟨815,false⟩) (.input ⟨1392,false⟩))) else
    (if v < 79966 then (.bank (.neg (.input ⟨126,false⟩)) (.neg (.input ⟨87,false⟩)) (.input ⟨1907,true⟩)) else (.conj (.input ⟨815,false⟩) (.input ⟨1399,false⟩)))) else
    (if v < 79980 then
    (if v < 79970 then (.bank (.input ⟨129,false⟩) (.neg (.input ⟨87,false⟩)) (.input ⟨1908,true⟩)) else (.conj (.input ⟨819,false⟩) (.input ⟨1504,true⟩))) else
    (if v < 79982 then (.side true 6 1 2 14) else
    (if v < 79986 then (.conj (.input ⟨822,false⟩) (.input ⟨1602,false⟩)) else (.conj (.input ⟨824,false⟩) (.input ⟨1707,true⟩)))))) else
    (if v < 80350 then
    (if v < 80051 then
    (if v < 80049 then (.side true 8 0 1 8) else (.side true 8 0 1 9)) else
    (if v < 80052 then (.bank (.neg (.input ⟨89,true⟩)) (.neg (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩))) (.input ⟨881,true⟩)) else
    (if v < 80057 then (.xor (.input ⟨921,true⟩) (.input ⟨97,true⟩)) else (.conj (.xor (.input ⟨922,true⟩) (.input ⟨972,true⟩)) (.input ⟨1202,true⟩))))) else
    (if v < 80355 then
    (if v < 80351 then (.side true 8 1 2 11) else (.xor (.input ⟨979,true⟩) (.input ⟨98,true⟩))) else
    (if v < 80356 then (.bank (.neg (.input ⟨122,false⟩)) (.neg (.xor (.input ⟨979,true⟩) (.input ⟨104,false⟩))) (.input ⟨1913,true⟩)) else
    (if v < 80357 then (.conj (.xor (.input ⟨973,true⟩) (.input ⟨992,false⟩)) (.input ⟨1307,false⟩)) else (.xor (.input ⟨979,true⟩) (.input ⟨99,true⟩)))))))

private def part26 (v : Nat) : E :=
  if v < 80780 then
    (if v < 80601 then
    (if v < 80480 then
    (if v < 80362 then
    (if v < 80361 then (.conj (.xor (.input ⟨974,true⟩) (.input ⟨997,false⟩)) (.input ⟨1343,false⟩)) else (.bank (.input ⟨126,false⟩) (.neg (.xor (.input ⟨979,true⟩) (.input ⟨104,false⟩))) (.input ⟨1914,true⟩))) else
    (if v < 80479 then (.conj (.xor (.input ⟨974,true⟩) (.input ⟨997,false⟩)) (.input ⟨1412,true⟩)) else (.side true 9 0 1 9))) else
    (if v < 80595 then
    (if v < 80594 then (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.input ⟨22,true⟩) (.input ⟨287,false⟩)) else (.side true 9 0 2 5)) else
    (if v < 80599 then (.xor (.input ⟨1034,true⟩) (.input ⟨58,false⟩)) else
    (if v < 80600 then (.bank (.neg (.input ⟨66,false⟩)) (.neg (.xor (.input ⟨1034,true⟩) (.input ⟨111,false⟩))) (.input ⟨1887,false⟩)) else (.conj (.xor (.input ⟨1024,true⟩) (.input ⟨1067,false⟩)) (.input ⟨587,false⟩)))))) else
    (if v < 80765 then
    (if v < 80606 then
    (if v < 80605 then (.xor (.input ⟨1034,true⟩) (.input ⟨69,false⟩)) else (.bank (.input ⟨77,false⟩) (.neg (.xor (.input ⟨1034,true⟩) (.input ⟨111,false⟩))) (.input ⟨1896,false⟩))) else
    (if v < 80764 then (.conj (.xor (.input ⟨1025,true⟩) (.input ⟨1076,false⟩)) (.input ⟨692,true⟩)) else (.side true 9 1 2 9))) else
    (if v < 80776 then
    (if v < 80766 then (.bank (.xor (.input ⟨1091,true⟩) (.input ⟨89,true⟩)) (.input ⟨90,true⟩) (.input ⟨889,false⟩)) else (.bank (.input ⟨117,false⟩) (.neg (.xor (.input ⟨1091,true⟩) (.input ⟨111,false⟩))) (.input ⟨1918,true⟩))) else
    (if v < 80777 then (.side true 9 1 2 11) else
    (if v < 80779 then (.xor (.input ⟨1091,true⟩) (.input ⟨105,true⟩)) else (.bank (.xor (.input ⟨1091,true⟩) (.input ⟨89,true⟩)) (.neg (.input ⟨91,true⟩)) (.input ⟨890,false⟩))))))) else
    (if v < 80907 then
    (if v < 80898 then
    (if v < 80896 then
    (if v < 80895 then (.conj (.xor (.input ⟨1085,true⟩) (.input ⟨1097,false⟩)) (.input ⟨1296,true⟩)) else (.side true 10 0 1 6)) else
    (if v < 80897 then (.xor (.input ⟨1132,true⟩) (.input ⟨70,false⟩)) else (.bank (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.neg (.input ⟨18,true⟩)) (.input ⟨263,true⟩)))) else
    (if v < 80903 then
    (if v < 80902 then (.conj (.xor (.input ⟨1130,true⟩) (.input ⟨1174,false⟩)) (.input ⟨635,true⟩)) else (.xor (.input ⟨1132,true⟩) (.input ⟨80,false⟩))) else
    (if v < 80904 then (.bank (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.input ⟨19,true⟩) (.input ⟨272,true⟩)) else
    (if v < 80906 then (.conj (.xor (.input ⟨1131,true⟩) (.input ⟨1182,false⟩)) (.input ⟨740,false⟩)) else (.side true 10 0 1 8))))) else
    (if v < 80918 then
    (if v < 80909 then
    (if v < 80908 then (.xor (.input ⟨1132,true⟩) (.input ⟨97,false⟩)) else (.bank (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.neg (.input ⟨20,true⟩)) (.input ⟨280,true⟩))) else
    (if v < 80915 then (.conj (.xor (.input ⟨1133,true⟩) (.input ⟨1190,true⟩)) (.input ⟨922,true⟩)) else
    (if v < 80917 then (.side true 10 0 1 9) else (.bank (.neg (.input ⟨89,true⟩)) (.neg (.xor (.input ⟨1132,true⟩) (.input ⟨90,true⟩))) (.input ⟨889,false⟩))))) else
    (if v < 80920 then
    (if v < 80919 then (.side true 10 0 1 10) else (.bank (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.input ⟨23,true⟩) (.input ⟨294,false⟩))) else
    (if v < 80921 then (.bank (.input ⟨91,true⟩) (.neg (.xor (.input ⟨1132,true⟩) (.input ⟨90,true⟩))) (.input ⟨896,true⟩)) else
    (if v < 80922 then (.side true 10 0 1 11) else (.bank (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.neg (.input ⟨23,true⟩)) (.input ⟨294,false⟩)))))))

private def part27 (v : Nat) : E :=
  if v < 81358 then
    (if v < 81321 then
    (if v < 81063 then
    (if v < 80926 then
    (if v < 80925 then (.xor (.input ⟨1132,true⟩) (.input ⟨112,true⟩)) else (.bank (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.input ⟨24,true⟩) (.input ⟨295,false⟩))) else
    (if v < 81061 then (.conj (.xor (.input ⟨1134,true⟩) (.input ⟨1191,true⟩)) (.input ⟨1345,false⟩)) else (.side true 10 0 2 10))) else
    (if v < 81202 then
    (if v < 81200 then (.bank (.input ⟨122,false⟩) (.neg (.xor (.input ⟨1139,true⟩) (.input ⟨117,false⟩))) (.input ⟨1924,true⟩)) else (.side true 10 1 2 9)) else
    (if v < 81203 then (.bank (.neg (.input ⟨111,false⟩)) (.neg (.xor (.input ⟨1196,true⟩) (.input ⟨117,false⟩))) (.input ⟨1918,false⟩)) else
    (if v < 81205 then (.side true 10 1 2 10) else (.bank (.input ⟨122,false⟩) (.neg (.xor (.input ⟨1196,true⟩) (.input ⟨117,false⟩))) (.input ⟨1924,true⟩)))))) else
    (if v < 81329 then
    (if v < 81323 then
    (if v < 81322 then (.side true 11 0 1 6) else (.xor (.input ⟨1237,true⟩) (.input ⟨71,false⟩))) else
    (if v < 81324 then (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.neg (.input ⟨18,true⟩)) (.input ⟨264,true⟩)) else
    (if v < 81328 then (.conj (.xor (.input ⟨1235,true⟩) (.input ⟨1279,false⟩)) (.input ⟨636,true⟩)) else (.xor (.input ⟨1237,true⟩) (.input ⟨81,false⟩))))) else
    (if v < 81354 then
    (if v < 81330 then (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.input ⟨19,true⟩) (.input ⟨273,true⟩)) else (.conj (.xor (.input ⟨1236,true⟩) (.input ⟨1287,false⟩)) (.input ⟨741,false⟩))) else
    (if v < 81355 then (.side true 11 0 1 10) else
    (if v < 81357 then (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.neg (.input ⟨22,true⟩)) (.input ⟨294,true⟩)) else (.side true 11 0 1 11)))))) else
    (if v < 81404 then
    (if v < 81364 then
    (if v < 81361 then
    (if v < 81360 then (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.input ⟨24,true⟩) (.input ⟨300,false⟩)) else (.side true 11 0 1 12)) else
    (if v < 81363 then (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨300,false⟩)) else (.xor (.input ⟨1237,true⟩) (.input ⟨118,true⟩)))) else
    (if v < 81395 then
    (if v < 81365 then (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.input ⟨25,true⟩) (.input ⟨301,false⟩)) else (.conj (.xor (.input ⟨1240,true⟩) (.input ⟨1297,true⟩)) (.input ⟨1451,false⟩))) else
    (if v < 81402 then (.side true 11 0 1 15) else
    (if v < 81403 then (.xor (.input ⟨1237,true⟩) (.input ⟨121,true⟩)) else (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.input ⟨28,true⟩) (.input ⟨304,false⟩)))))) else
    (if v < 81501 then
    (if v < 81498 then
    (if v < 81497 then (.conj (.xor (.input ⟨1243,true⟩) (.input ⟨1300,true⟩)) (.input ⟨1766,false⟩)) else (.side true 11 0 2 10)) else
    (if v < 81499 then (.bank (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) (.neg (.input ⟨22,true⟩)) (.input ⟨294,true⟩)) else
    (if v < 81500 then (.bank (.neg (.input ⟨117,false⟩)) (.neg (.xor (.input ⟨1244,true⟩) (.input ⟨122,false⟩))) (.input ⟨1924,false⟩)) else (.side true 11 0 2 11)))) else
    (if v < 81550 then
    (if v < 81549 then (.bank (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) (.input ⟨24,true⟩) (.input ⟨300,false⟩)) else (.side true 11 1 2 0)) else
    (if v < 81553 then (.xor (.input ⟨1301,true⟩) (.input ⟨8,false⟩)) else
    (if v < 81554 then (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.input ⟨1856,false⟩)) else (.conj (.xor (.input ⟨1224,false⟩) (.input ⟨1231,false⟩)) (.input ⟨208,true⟩)))))))

private def part28 (v : Nat) : E :=
  if v < 81829 then
    (if v < 81749 then
    (if v < 81642 then
    (if v < 81566 then
    (if v < 81565 then (.xor (.input ⟨1301,true⟩) (.input ⟨98,false⟩)) else (.bank (.input ⟨104,false⟩) (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.input ⟨1913,false⟩))) else
    (if v < 81639 then (.conj (.xor (.input ⟨1295,true⟩) (.input ⟨1307,false⟩)) (.input ⟨992,true⟩)) else (.side true 11 1 2 10))) else
    (if v < 81644 then
    (if v < 81643 then (.side true 11 1 2 11) else (.bank (.xor (.input ⟨1301,true⟩) (.input ⟨91,true⟩)) (.input ⟨92,true⟩) (.input ⟨902,false⟩))) else
    (if v < 81747 then (.bank (.input ⟨126,false⟩) (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.input ⟨1929,true⟩)) else
    (if v < 81748 then (.side true 12 0 1 6) else (.xor (.input ⟨1342,true⟩) (.input ⟨72,false⟩)))))) else
    (if v < 81756 then
    (if v < 81754 then
    (if v < 81750 then (.bank (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.neg (.input ⟨18,true⟩)) (.input ⟨265,true⟩)) else (.conj (.xor (.input ⟨1340,true⟩) (.input ⟨1384,false⟩)) (.input ⟨637,true⟩))) else
    (if v < 81755 then (.xor (.input ⟨1342,true⟩) (.input ⟨82,false⟩)) else (.bank (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.input ⟨19,true⟩) (.input ⟨274,true⟩)))) else
    (if v < 81796 then
    (if v < 81793 then (.conj (.xor (.input ⟨1341,true⟩) (.input ⟨1392,false⟩)) (.input ⟨742,false⟩)) else (.side true 12 0 1 11)) else
    (if v < 81821 then (.side true 12 0 1 12) else
    (if v < 81828 then (.side true 12 0 1 15) else (.xor (.input ⟨1342,true⟩) (.input ⟨125,true⟩))))))) else
    (if v < 81979 then
    (if v < 81938 then
    (if v < 81936 then
    (if v < 81830 then (.bank (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.input ⟨28,true⟩) (.input ⟨308,false⟩)) else (.conj (.xor (.input ⟨1348,true⟩) (.input ⟨1405,true⟩)) (.input ⟨1767,false⟩))) else
    (if v < 81937 then (.side true 12 0 2 11) else (.bank (.xor (.input ⟨1349,true⟩) (.input ⟨24,true⟩)) (.neg (.input ⟨23,true⟩)) (.input ⟨300,true⟩)))) else
    (if v < 81941 then
    (if v < 81939 then (.bank (.neg (.input ⟨122,false⟩)) (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))) (.input ⟨1929,false⟩)) else (.side true 12 0 2 12)) else
    (if v < 81975 then (.bank (.input ⟨129,false⟩) (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))) (.input ⟨1933,true⟩)) else
    (if v < 81976 then (.side true 12 1 2 0) else (.xor (.input ⟨1406,true⟩) (.input ⟨9,false⟩)))))) else
    (if v < 82012 then
    (if v < 82006 then
    (if v < 81980 then (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.input ⟨1857,false⟩)) else (.conj (.xor (.input ⟨1329,false⟩) (.input ⟨1336,false⟩)) (.input ⟨213,true⟩))) else
    (if v < 82007 then (.side true 12 1 2 4) else
    (if v < 82011 then (.xor (.input ⟨1406,true⟩) (.input ⟨49,false⟩)) else (.bank (.neg (.input ⟨54,false⟩)) (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.input ⟨1880,false⟩))))) else
    (if v < 82014 then
    (if v < 82013 then (.conj (.xor (.input ⟨1365,false⟩) (.input ⟨1372,false⟩)) (.input ⟨500,false⟩)) else (.xor (.input ⟨1406,true⟩) (.input ⟨61,false⟩))) else
    (if v < 82069 then (.conj (.xor (.input ⟨1375,false⟩) (.input ⟨1382,false⟩)) (.input ⟨532,false⟩)) else
    (if v < 82070 then (.side true 12 1 2 10) else (.xor (.input ⟨1406,true⟩) (.input ⟨112,false⟩)))))))

private def part29 (v : Nat) : E :=
  if v < 82401 then
    (if v < 82236 then
    (if v < 82081 then
    (if v < 82078 then
    (if v < 82077 then (.conj (.xor (.input ⟨1402,true⟩) (.input ⟨1421,false⟩)) (.input ⟨1134,true⟩)) else (.bank (.input ⟨122,false⟩) (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.input ⟨1929,false⟩))) else
    (if v < 82080 then (.side true 12 1 2 11) else (.bank (.neg (.input ⟨122,false⟩)) (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.input ⟨1929,false⟩)))) else
    (if v < 82232 then
    (if v < 82083 then (.side true 12 1 2 12) else (.bank (.input ⟨129,false⟩) (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.input ⟨1933,true⟩))) else
    (if v < 82233 then (.side true 13 0 1 12) else
    (if v < 82235 then (.bank (.xor (.input ⟨1447,true⟩) (.input ⟨25,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨305,true⟩)) else (.side true 13 0 1 13))))) else
    (if v < 82374 then
    (if v < 82367 then
    (if v < 82366 then (.bank (.xor (.input ⟨1447,true⟩) (.input ⟨25,true⟩)) (.input ⟨26,true⟩) (.input ⟨309,false⟩)) else (.side true 13 0 2 11)) else
    (if v < 82371 then (.xor (.input ⟨1454,true⟩) (.input ⟨118,false⟩)) else
    (if v < 82372 then (.bank (.neg (.input ⟨122,false⟩)) (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.input ⟨1930,false⟩)) else (.conj (.xor (.input ⟨1451,true⟩) (.input ⟨1529,false⟩)) (.input ⟨1316,false⟩))))) else
    (if v < 82376 then
    (if v < 82375 then (.bank (.input ⟨126,false⟩) (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.input ⟨1933,false⟩)) else (.side true 13 0 2 12)) else
    (if v < 82378 then (.bank (.xor (.input ⟨1454,true⟩) (.input ⟨25,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨305,true⟩)) else
    (if v < 82379 then (.side true 13 0 2 13) else (.bank (.xor (.input ⟨1454,true⟩) (.input ⟨25,true⟩)) (.input ⟨26,true⟩) (.input ⟨309,false⟩))))))) else
    (if v < 82519 then
    (if v < 82495 then
    (if v < 82405 then
    (if v < 82402 then (.side true 13 1 2 0) else (.xor (.input ⟨1511,true⟩) (.input ⟨10,false⟩))) else
    (if v < 82406 then (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨1511,true⟩) (.input ⟨129,false⟩))) (.input ⟨1858,false⟩)) else (.conj (.xor (.input ⟨1434,false⟩) (.input ⟨1441,false⟩)) (.input ⟨217,true⟩)))) else
    (if v < 82503 then
    (if v < 82502 then (.side true 13 1 2 10) else (.xor (.input ⟨1511,true⟩) (.input ⟨118,false⟩))) else
    (if v < 82517 then (.conj (.xor (.input ⟨1508,true⟩) (.input ⟨1529,false⟩)) (.input ⟨1240,false⟩)) else
    (if v < 82518 then (.side true 13 1 2 12) else (.bank (.xor (.input ⟨1511,true⟩) (.input ⟨93,true⟩)) (.neg (.input ⟨92,true⟩)) (.input ⟨907,true⟩)))))) else
    (if v < 82586 then
    (if v < 82561 then
    (if v < 82560 then (.bank (.neg (.input ⟨126,false⟩)) (.neg (.xor (.input ⟨1511,true⟩) (.input ⟨129,false⟩))) (.input ⟨1933,false⟩)) else (.side true 14 0 1 3)) else
    (if v < 82562 then (.xor (.input ⟨1552,true⟩) (.input ⟨38,false⟩)) else
    (if v < 82563 then (.bank (.xor (.input ⟨1552,true⟩) (.input ⟨26,true⟩)) (.neg (.input ⟨15,true⟩)) (.input ⟨234,true⟩)) else (.conj (.xor (.input ⟨1547,true⟩) (.input ⟨1564,false⟩)) (.input ⟨324,true⟩))))) else
    (if v < 82598 then
    (if v < 82593 then (.side true 14 0 1 5) else (.xor (.input ⟨1552,true⟩) (.input ⟨74,false⟩))) else
    (if v < 82599 then (.conj (.xor (.input ⟨1550,true⟩) (.input ⟨1594,false⟩)) (.input ⟨717,true⟩)) else
    (if v < 82600 then (.side true 14 0 1 6) else (.xor (.input ⟨1552,true⟩) (.input ⟨74,false⟩)))))))

private def part30 (v : Nat) : E :=
  if v < 82816 then
    (if v < 82671 then
    (if v < 82608 then
    (if v < 82606 then
    (if v < 82602 then (.bank (.xor (.input ⟨1552,true⟩) (.input ⟨26,true⟩)) (.neg (.input ⟨18,true⟩)) (.input ⟨267,true⟩)) else (.conj (.xor (.input ⟨1550,true⟩) (.input ⟨1594,false⟩)) (.input ⟨639,true⟩))) else
    (if v < 82607 then (.xor (.input ⟨1552,true⟩) (.input ⟨84,false⟩)) else (.bank (.xor (.input ⟨1552,true⟩) (.input ⟨26,true⟩)) (.input ⟨19,true⟩) (.input ⟨276,true⟩)))) else
    (if v < 82663 then
    (if v < 82662 then (.conj (.xor (.input ⟨1551,true⟩) (.input ⟨1602,false⟩)) (.input ⟨744,false⟩)) else (.side true 14 0 1 12)) else
    (if v < 82664 then (.xor (.input ⟨1552,true⟩) (.input ⟨123,false⟩)) else
    (if v < 82665 then (.bank (.xor (.input ⟨1552,true⟩) (.input ⟨26,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨306,true⟩)) else (.conj (.xor (.input ⟨1557,true⟩) (.input ⟨1614,true⟩)) (.input ⟨1346,true⟩)))))) else
    (if v < 82734 then
    (if v < 82729 then
    (if v < 82728 then (.side true 14 0 1 13) else (.side true 14 0 2 5)) else
    (if v < 82733 then (.xor (.input ⟨1559,true⟩) (.input ⟨63,false⟩)) else (.bank (.neg (.input ⟨66,false⟩)) (.neg (.xor (.input ⟨1559,true⟩) (.input ⟨131,false⟩))) (.input ⟨1892,false⟩)))) else
    (if v < 82739 then
    (if v < 82735 then (.conj (.xor (.input ⟨1549,true⟩) (.input ⟨1592,false⟩)) (.input ⟨612,false⟩)) else (.xor (.input ⟨1559,true⟩) (.input ⟨74,false⟩))) else
    (if v < 82740 then (.bank (.input ⟨77,false⟩) (.neg (.xor (.input ⟨1559,true⟩) (.input ⟨131,false⟩))) (.input ⟨1901,false⟩)) else
    (if v < 82814 then (.conj (.xor (.input ⟨1550,true⟩) (.input ⟨1601,false⟩)) (.input ⟨717,true⟩)) else (.side true 14 0 2 13)))))) else
    (if v < 83110 then
    (if v < 82864 then
    (if v < 82859 then
    (if v < 82858 then (.bank (.neg (.input ⟨129,false⟩)) (.neg (.xor (.input ⟨1559,true⟩) (.input ⟨131,false⟩))) (.input ⟨1936,false⟩)) else (.side true 14 1 2 4)) else
    (if v < 82863 then (.xor (.input ⟨1616,true⟩) (.input ⟨51,false⟩)) else (.bank (.neg (.input ⟨54,false⟩)) (.neg (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩))) (.input ⟨1882,false⟩)))) else
    (if v < 82866 then
    (if v < 82865 then (.conj (.xor (.input ⟨1575,false⟩) (.input ⟨1582,false⟩)) (.input ⟨507,false⟩)) else (.xor (.input ⟨1616,true⟩) (.input ⟨63,false⟩))) else
    (if v < 82956 then (.conj (.xor (.input ⟨1585,false⟩) (.input ⟨1592,false⟩)) (.input ⟨534,false⟩)) else
    (if v < 82958 then (.side true 14 1 2 13) else (.bank (.neg (.input ⟨129,false⟩)) (.neg (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩))) (.input ⟨1936,false⟩)))))) else
    (if v < 83446 then
    (if v < 83405 then
    (if v < 83111 then (.side true 15 0 1 14) else (.bank (.xor (.input ⟨1657,true⟩) (.input ⟨27,true⟩)) (.neg (.input ⟨26,true⟩)) (.input ⟨312,true⟩))) else
    (if v < 83440 then (.side true 15 1 2 14) else
    (if v < 83441 then (.side true 16 0 1 4) else (.xor (.input ⟨1762,true⟩) (.input ⟨53,false⟩))))) else
    (if v < 83448 then
    (if v < 83447 then (.conj (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩)) (.input ⟨510,false⟩)) else (.xor (.input ⟨1762,true⟩) (.input ⟨65,false⟩))) else
    (if v < 83449 then (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨17,true⟩) (.input ⟨259,true⟩)) else
    (if v < 83529 then (.conj (.xor (.input ⟨1759,true⟩) (.input ⟨1795,false⟩)) (.input ⟨536,false⟩)) else (.side true 16 0 1 12))))))

private def part31 (v : Nat) : E :=
  if v < 83753 then
    (if v < 83678 then
    (if v < 83536 then
    (if v < 83532 then
    (if v < 83531 then (.xor (.input ⟨1762,true⟩) (.input ⟨125,false⟩)) else (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨308,true⟩))) else
    (if v < 83535 then (.conj (.xor (.input ⟨1767,true⟩) (.input ⟨1824,true⟩)) (.input ⟨1348,true⟩)) else (.conj (.xor (.input ⟨1767,true⟩) (.input ⟨1824,true⟩)) (.input ⟨1427,false⟩)))) else
    (if v < 83538 then
    (if v < 83537 then (.xor (.input ⟨1762,true⟩) (.input ⟨128,false⟩)) else (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨25,true⟩) (.input ⟨311,true⟩))) else
    (if v < 83541 then (.conj (.xor (.input ⟨1768,true⟩) (.input ⟨1825,true⟩)) (.input ⟨1453,false⟩)) else
    (if v < 83675 then (.conj (.xor (.input ⟨1768,true⟩) (.input ⟨1825,true⟩)) (.input ⟨1532,true⟩)) else (.side true 16 1 2 0))))) else
    (if v < 83730 then
    (if v < 83696 then
    (if v < 83682 then (.conj (.input ⟨1749,false⟩) (.input ⟨223,true⟩)) else (.conj (.input ⟨1774,false⟩) (.input ⟨405,true⟩))) else
    (if v < 83700 then (.side true 16 1 2 4) else
    (if v < 83701 then (.conj (.input ⟨1785,false⟩) (.input ⟨510,false⟩)) else (.conj (.input ⟨1795,false⟩) (.input ⟨536,false⟩))))) else
    (if v < 83735 then
    (if v < 83734 then (.side true 16 1 2 9) else (.conj (.input ⟨1821,true⟩) (.input ⟨1112,false⟩))) else
    (if v < 83748 then (.conj (.input ⟨1822,true⟩) (.input ⟨1138,false⟩)) else
    (if v < 83752 then (.side true 16 1 2 11) else (.conj (.input ⟨1823,true⟩) (.input ⟨1322,false⟩))))))) else
    (if v < 83763 then
    (if v < 83758 then
    (if v < 83755 then
    (if v < 83754 then (.conj (.input ⟨1824,true⟩) (.input ⟨1348,false⟩)) else (.bank (.neg (.input ⟨96,true⟩)) (.input ⟨92,true⟩) (.input ⟨910,true⟩))) else
    (if v < 83757 then (.conj (.input ⟨1824,true⟩) (.input ⟨1405,false⟩)) else (.side true 16 1 2 12))) else
    (if v < 83760 then
    (if v < 83759 then (.conj (.input ⟨1824,true⟩) (.input ⟨1348,true⟩)) else (.bank (.neg (.input ⟨96,true⟩)) (.neg (.input ⟨92,true⟩)) (.input ⟨910,true⟩))) else
    (if v < 83761 then (.conj (.input ⟨1824,true⟩) (.input ⟨1405,true⟩)) else
    (if v < 83762 then (.conj (.input ⟨1824,true⟩) (.input ⟨1427,false⟩)) else (.conj (.input ⟨1825,true⟩) (.input ⟨1453,false⟩)))))) else
    (if v < 83775 then
    (if v < 83765 then
    (if v < 83764 then (.bank (.neg (.input ⟨96,true⟩)) (.input ⟨93,true⟩) (.input ⟨913,true⟩)) else (.conj (.input ⟨1825,true⟩) (.input ⟨1510,false⟩))) else
    (if v < 83766 then (.conj (.input ⟨1825,true⟩) (.input ⟨1532,true⟩)) else
    (if v < 83771 then (.side true 16 1 2 13) else (.conj (.input ⟨1826,true⟩) (.input ⟨1558,false⟩))))) else
    (if v < 83778 then
    (if v < 83777 then (.side true 16 1 2 14) else (.bank (.neg (.input ⟨96,true⟩)) (.neg (.input ⟨94,true⟩)) (.input ⟨915,true⟩))) else
    (if v < 83779 then (.conj (.input ⟨1826,true⟩) (.input ⟨1615,true⟩)) else
    (if v < 83780 then (.conj (.input ⟨1826,true⟩) (.input ⟨1637,false⟩)) else (.bank (.neg (.input ⟨96,true⟩)) (.input ⟨95,true⟩) (.input ⟨916,true⟩)))))))

def signals (v : Nat) : E :=
  if v < 76294 then
    (if v < 73756 then
    (if v < 69917 then
    (if v < 64651 then
    (if v < 63663 then (part0 v) else (part1 v)) else
    (if v < 66460 then (part2 v) else (part3 v))) else
    (if v < 71900 then
    (if v < 71230 then (part4 v) else (part5 v)) else
    (if v < 73710 then (part6 v) else (part7 v)))) else
    (if v < 74335 then
    (if v < 73930 then
    (if v < 73793 then (part8 v) else (part9 v)) else
    (if v < 74046 then (part10 v) else (part11 v))) else
    (if v < 75662 then
    (if v < 74735 then (part12 v) else (part13 v)) else
    (if v < 76075 then (part14 v) else (part15 v))))) else
    (if v < 79477 then
    (if v < 77653 then
    (if v < 77320 then
    (if v < 77114 then (part16 v) else (part17 v)) else
    (if v < 77512 then (part18 v) else (part19 v))) else
    (if v < 78248 then
    (if v < 77768 then (part20 v) else (part21 v)) else
    (if v < 79050 then (part22 v) else (part23 v)))) else
    (if v < 81561 then
    (if v < 80358 then
    (if v < 79895 then (part24 v) else (part25 v)) else
    (if v < 80924 then (part26 v) else (part27 v))) else
    (if v < 82601 then
    (if v < 82071 then (part28 v) else (part29 v)) else
    (if v < 83530 then (part30 v) else (part31 v)))))

end Db666.ThetaT.LBatch.C26.ClawTable
