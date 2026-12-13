import LClawCheck

/-! Expressions for every auxiliary read by the K₁,₃ subcertificates. -/

namespace Db666.ThetaT.LBatch.W.ClawTable

open K13 Claw

set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

private def part0 (v : Nat) : E :=
  if v < 63646 then
    (if v < 63624 then
    (if v < 63600 then
    (if v < 63597 then
    (if v < 63595 then (.xor (.input ⟨228,false⟩) (.input ⟨15,true⟩)) else (.xor (.input ⟨410,true⟩) (.input ⟨1,false⟩))) else
    (if v < 63599 then (.xor (.input ⟨512,true⟩) (.input ⟨540,false⟩)) else (.xor (.input ⟨515,true⟩) (.input ⟨57,true⟩)))) else
    (if v < 63606 then
    (if v < 63601 then (.xor (.input ⟨515,true⟩) (.input ⟨540,true⟩)) else (.xor (.input ⟨512,true⟩) (.input ⟨2,false⟩))) else
    (if v < 63607 then (.xor (.input ⟨617,true⟩) (.input ⟨645,false⟩)) else
    (if v < 63608 then (.xor (.input ⟨620,true⟩) (.input ⟨3,false⟩)) else (.xor (.input ⟨620,true⟩) (.input ⟨68,true⟩)))))) else
    (if v < 63633 then
    (if v < 63630 then
    (if v < 63625 then (.xor (.input ⟨826,true⟩) (.input ⟨842,false⟩)) else (.xor (.input ⟨830,true⟩) (.input ⟨5,false⟩))) else
    (if v < 63632 then (.xor (.input ⟨830,false⟩) (.input ⟨826,false⟩)) else (.xor (.input ⟨842,false⟩) (.input ⟨32,false⟩)))) else
    (if v < 63641 then
    (if v < 63635 then (.xor (.input ⟨1009,true⟩) (.input ⟨6,false⟩)) else (.xor (.input ⟨1114,true⟩) (.input ⟨1145,false⟩))) else
    (if v < 63642 then (.xor (.input ⟨1120,false⟩) (.input ⟨1114,false⟩)) else
    (if v < 63644 then (.xor (.input ⟨1145,false⟩) (.input ⟨97,false⟩)) else (.xor (.input ⟨1219,true⟩) (.input ⟨1250,false⟩))))))) else
    (if v < 63665 then
    (if v < 63653 then
    (if v < 63650 then
    (if v < 63647 then (.xor (.input ⟨1225,true⟩) (.input ⟨98,false⟩)) else (.xor (.input ⟨1225,true⟩) (.input ⟨1250,true⟩))) else
    (if v < 63651 then (.xor (.input ⟨1225,false⟩) (.input ⟨1219,false⟩)) else (.xor (.input ⟨1250,false⟩) (.input ⟨98,false⟩)))) else
    (if v < 63655 then
    (if v < 63654 then (.xor (.input ⟨1324,true⟩) (.input ⟨1355,false⟩)) else (.xor (.input ⟨1330,true⟩) (.input ⟨9,false⟩))) else
    (if v < 63659 then (.xor (.input ⟨1330,true⟩) (.input ⟨99,false⟩)) else
    (if v < 63660 then (.xor (.input ⟨1330,false⟩) (.input ⟨1324,false⟩)) else (.xor (.input ⟨1355,false⟩) (.input ⟨99,false⟩)))))) else
    (if v < 63669 then
    (if v < 63667 then
    (if v < 63666 then (.xor (.input ⟨1435,true⟩) (.input ⟨1460,true⟩)) else (.xor (.input ⟨1429,true⟩) (.input ⟨10,false⟩))) else
    (if v < 63668 then (.xor (.input ⟨1429,true⟩) (.input ⟨37,false⟩)) else (.xor (.input ⟨1435,false⟩) (.input ⟨1429,false⟩)))) else
    (if v < 63675 then
    (if v < 63674 then (.xor (.input ⟨1460,false⟩) (.input ⟨100,false⟩)) else (.xor (.input ⟨1540,true⟩) (.input ⟨1565,true⟩))) else
    (if v < 63676 then (.xor (.input ⟨1534,true⟩) (.input ⟨11,false⟩)) else
    (if v < 63683 then (.xor (.input ⟨1534,true⟩) (.input ⟨38,false⟩)) else (.xor (.input ⟨1645,true⟩) (.input ⟨1670,true⟩)))))))

private def part1 (v : Nat) : E :=
  if v < 64690 then
    (if v < 63774 then
    (if v < 63697 then
    (if v < 63687 then
    (if v < 63686 then (.xor (.input ⟨1639,true⟩) (.input ⟨12,false⟩)) else (.xor (.input ⟨1645,false⟩) (.input ⟨1639,false⟩))) else
    (if v < 63695 then (.xor (.input ⟨1670,false⟩) (.input ⟨102,false⟩)) else (.xor (.input ⟨1750,false⟩) (.input ⟨1744,false⟩)))) else
    (if v < 63700 then
    (if v < 63698 then (.xor (.input ⟨1775,false⟩) (.input ⟨40,false⟩)) else (.xor (.input ⟨1848,true⟩) (.input ⟨1865,false⟩))) else
    (if v < 63701 then (.xor (.input ⟨1853,true⟩) (.input ⟨104,false⟩)) else
    (if v < 63703 then (.xor (.input ⟨1853,true⟩) (.input ⟨1865,true⟩)) else (.xor (.input ⟨1848,true⟩) (.input ⟨41,false⟩)))))) else
    (if v < 64384 then
    (if v < 64276 then
    (if v < 63785 then (.xor (.input ⟨279,true⟩) (.input ⟨229,true⟩)) else (.xor (.input ⟨280,true⟩) (.input ⟨230,true⟩))) else
    (if v < 64383 then (.xor (.input ⟨1786,false⟩) (.input ⟨1770,true⟩)) else (.conj (.input ⟨418,false⟩) (.xor (.input ⟨1786,false⟩) (.input ⟨1770,true⟩))))) else
    (if v < 64521 then
    (if v < 64511 then (.xor (.input ⟨1775,false⟩) (.input ⟨53,true⟩)) else (.xor (.input ⟨828,true⟩) (.input ⟨863,false⟩))) else
    (if v < 64538 then (.xor (.input ⟨863,false⟩) (.input ⟨840,true⟩)) else
    (if v < 64658 then (.xor (.input ⟨517,true⟩) (.input ⟨572,true⟩)) else (.xor (.input ⟨1850,true⟩) (.input ⟨1886,false⟩))))))) else
    (if v < 65050 then
    (if v < 64717 then
    (if v < 64692 then
    (if v < 64691 then (.bank (.xor (.input ⟨512,true⟩) (.input ⟨2,false⟩)) (.xor (.input ⟨830,true⟩) (.input ⟨5,false⟩)) (.input ⟨148,true⟩)) else (.xor (.input ⟨514,true⟩) (.input ⟨539,true⟩))) else
    (if v < 64694 then (.conj (.xor (.input ⟨514,true⟩) (.input ⟨539,true⟩)) (.xor (.input ⟨828,true⟩) (.input ⟨863,false⟩))) else (.xor (.neg (.xor (.input ⟨512,true⟩) (.input ⟨830,true⟩))) (.input ⟨56,true⟩)))) else
    (if v < 64999 then
    (if v < 64745 then (.xor (.input ⟨517,true⟩) (.input ⟨542,true⟩)) else (.xor (.input ⟨519,true⟩) (.input ⟨544,true⟩))) else
    (if v < 65048 then (.xor (.input ⟨872,false⟩) (.input ⟨841,true⟩)) else
    (if v < 65049 then (.bank (.xor (.input ⟨620,true⟩) (.input ⟨3,false⟩)) (.xor (.input ⟨1330,true⟩) (.input ⟨9,false⟩)) (.input ⟨163,true⟩)) else (.bank (.neg (.xor (.input ⟨1330,true⟩) (.input ⟨99,false⟩))) (.neg (.xor (.input ⟨620,true⟩) (.input ⟨68,true⟩))) (.input ⟨957,false⟩)))))) else
    (if v < 66533 then
    (if v < 65052 then
    (if v < 65051 then (.xor (.input ⟨624,true⟩) (.input ⟨679,true⟩)) else (.xor (.input ⟨1327,true⟩) (.input ⟨1385,false⟩))) else
    (if v < 65054 then (.conj (.xor (.input ⟨624,true⟩) (.input ⟨679,true⟩)) (.xor (.input ⟨1327,true⟩) (.input ⟨1385,false⟩))) else
    (if v < 66311 then (.xor (.neg (.xor (.input ⟨620,true⟩) (.input ⟨1330,true⟩))) (.input ⟨72,true⟩)) else (.xor (.input ⟨1854,true⟩) (.input ⟨1866,true⟩))))) else
    (if v < 66967 then
    (if v < 66630 then (.xor (.input ⟨1855,true⟩) (.input ⟨1867,true⟩)) else (.bank (.xor (.input ⟨1145,false⟩) (.input ⟨97,false⟩)) (.neg (.xor (.input ⟨1225,true⟩) (.input ⟨98,false⟩))) (.input ⟨980,true⟩))) else
    (if v < 67013 then (.xor (.input ⟨1544,true⟩) (.input ⟨1569,true⟩)) else
    (if v < 67018 then (.xor (.input ⟨1857,true⟩) (.input ⟨1914,true⟩)) else (.xor (.input ⟨1857,true⟩) (.input ⟨1869,true⟩)))))))

private def part2 (v : Nat) : E :=
  if v < 68028 then
    (if v < 67517 then
    (if v < 67203 then
    (if v < 67135 then
    (if v < 67134 then (.bank (.xor (.input ⟨1355,false⟩) (.input ⟨99,false⟩)) (.neg (.xor (.input ⟨1853,true⟩) (.input ⟨104,false⟩))) (.input ⟨997,true⟩)) else (.xor (.input ⟨1412,true⟩) (.input ⟨1361,true⟩))) else
    (if v < 67137 then (.conj (.xor (.input ⟨1412,true⟩) (.input ⟨1361,true⟩)) (.xor (.input ⟨1857,true⟩) (.input ⟨1914,true⟩))) else (.xor (.neg (.xor (.input ⟨1355,false⟩) (.input ⟨1853,true⟩))) (.input ⟨126,true⟩)))) else
    (if v < 67281 then
    (if v < 67204 then (.bank (.xor (.input ⟨1429,true⟩) (.input ⟨10,false⟩)) (.xor (.input ⟨1534,true⟩) (.input ⟨11,false⟩)) (.input ⟨214,true⟩)) else (.bank (.neg (.xor (.input ⟨1534,true⟩) (.input ⟨38,false⟩))) (.neg (.xor (.input ⟨1429,true⟩) (.input ⟨37,false⟩))) (.input ⟨396,false⟩))) else
    (if v < 67440 then (.xor (.input ⟨1517,true⟩) (.input ⟨1466,true⟩)) else
    (if v < 67516 then (.xor (.input ⟨1727,true⟩) (.input ⟨1676,true⟩)) else (.side false 1 1 2 9))))) else
    (if v < 67522 then
    (if v < 67519 then
    (if v < 67518 then (.xor (.input ⟨228,false⟩) (.input ⟨21,true⟩)) else (.bank (.neg (.input ⟨33,false⟩)) (.neg (.xor (.input ⟨228,false⟩) (.input ⟨15,true⟩))) (.input ⟨319,false⟩))) else
    (if v < 67521 then (.conj (.xor (.input ⟨279,true⟩) (.input ⟨229,true⟩)) (.input ⟨1022,false⟩)) else (.xor (.input ⟨228,false⟩) (.input ⟨22,true⟩)))) else
    (if v < 67836 then
    (if v < 67835 then (.conj (.xor (.input ⟨280,true⟩) (.input ⟨230,true⟩)) (.input ⟨1113,false⟩)) else (.side false 3 0 1 4)) else
    (if v < 68020 then (.bank (.xor (.input ⟨410,true⟩) (.input ⟨1,false⟩)) (.input ⟨2,false⟩) (.input ⟨133,true⟩)) else
    (if v < 68023 then (.side false 3 0 2 10) else (.conj (.input ⟨412,false⟩) (.input ⟨1156,false⟩))))))) else
    (if v < 68248 then
    (if v < 68083 then
    (if v < 68078 then
    (if v < 68074 then (.conj (.input ⟨413,false⟩) (.input ⟨1245,false⟩)) else (.side false 3 0 2 16)) else
    (if v < 68081 then (.conj (.input ⟨418,false⟩) (.input ⟨1770,true⟩)) else (.conj (.input ⟨419,false⟩) (.input ⟨1876,true⟩)))) else
    (if v < 68089 then
    (if v < 68088 then (.side false 3 1 2 1) else (.bank (.input ⟨45,true⟩) (.neg (.input ⟨88,true⟩)) (.input ⟨933,true⟩))) else
    (if v < 68094 then (.conj (.input ⟨456,true⟩) (.input ⟨853,false⟩)) else
    (if v < 68247 then (.conj (.input ⟨474,false⟩) (.input ⟨1861,true⟩)) else (.side false 4 0 1 10))))) else
    (if v < 68395 then
    (if v < 68252 then
    (if v < 68251 then (.xor (.input ⟨515,true⟩) (.input ⟨59,true⟩)) else (.bank (.neg (.input ⟨97,false⟩)) (.neg (.xor (.input ⟨515,true⟩) (.input ⟨57,true⟩))) (.input ⟨945,false⟩))) else
    (if v < 68394 then (.conj (.xor (.input ⟨517,true⟩) (.input ⟨572,true⟩)) (.input ⟨1166,false⟩)) else (.side false 4 0 2 10))) else
    (if v < 68420 then
    (if v < 68398 then (.xor (.input ⟨512,true⟩) (.input ⟨59,true⟩)) else (.conj (.xor (.input ⟨517,true⟩) (.input ⟨542,true⟩)) (.input ⟨1166,false⟩))) else
    (if v < 68421 then (.side false 4 0 2 12) else
    (if v < 68424 then (.xor (.input ⟨512,true⟩) (.input ⟨61,true⟩)) else (.conj (.xor (.input ⟨519,true⟩) (.input ⟨544,true⟩)) (.input ⟨1376,false⟩)))))))

private def part3 (v : Nat) : E :=
  if v < 70932 then
    (if v < 70124 then
    (if v < 69785 then
    (if v < 69783 then
    (if v < 69779 then (.side false 7 1 2 5) else (.xor (.input ⟨842,false⟩) (.input ⟨56,false⟩))) else
    (if v < 69784 then (.bank (.neg (.input ⟨29,false⟩)) (.neg (.xor (.input ⟨842,false⟩) (.input ⟨32,false⟩))) (.input ⟨330,true⟩)) else (.conj (.xor (.input ⟨863,false⟩) (.input ⟨840,true⟩)) (.input ⟨539,true⟩)))) else
    (if v < 69968 then
    (if v < 69786 then (.xor (.input ⟨842,false⟩) (.input ⟨67,false⟩)) else (.conj (.xor (.input ⟨872,false⟩) (.input ⟨841,true⟩)) (.input ⟨619,false⟩))) else
    (if v < 69969 then (.side false 9 0 2 9) else
    (if v < 70121 then (.bank (.xor (.input ⟨1009,true⟩) (.input ⟨6,false⟩)) (.input ⟨7,false⟩) (.input ⟨188,true⟩)) else (.side false 9 0 1 12))))) else
    (if v < 70182 then
    (if v < 70178 then
    (if v < 70128 then (.conj (.input ⟨1016,false⟩) (.input ⟨1407,true⟩)) else (.conj (.input ⟨1017,false⟩) (.input ⟨1512,false⟩))) else
    (if v < 70179 then (.side false 9 1 2 4) else (.conj (.input ⟨1035,false⟩) (.input ⟨466,true⟩)))) else
    (if v < 70638 then
    (if v < 70344 then (.conj (.input ⟨1036,false⟩) (.input ⟨571,false⟩)) else (.side false 10 0 1 10)) else
    (if v < 70790 then (.side false 10 1 2 10) else
    (if v < 70792 then (.side false 11 0 1 10) else (.bank (.neg (.input ⟨97,false⟩)) (.neg (.xor (.input ⟨1225,true⟩) (.input ⟨98,false⟩))) (.input ⟨980,true⟩))))))) else
    (if v < 71989 then
    (if v < 71230 then
    (if v < 71078 then
    (if v < 71077 then (.side false 11 0 2 10) else (.side false 11 1 2 11)) else
    (if v < 71229 then (.bank (.xor (.input ⟨1250,false⟩) (.input ⟨98,false⟩)) (.input ⟨99,false⟩) (.input ⟨987,true⟩)) else (.side false 12 0 1 11))) else
    (if v < 71814 then
    (if v < 71813 then (.bank (.xor (.input ⟨1330,true⟩) (.input ⟨9,false⟩)) (.neg (.input ⟨8,false⟩)) (.input ⟨203,false⟩)) else (.side false 13 0 2 13)) else
    (if v < 71980 then (.bank (.xor (.input ⟨1429,true⟩) (.input ⟨10,false⟩)) (.input ⟨11,false⟩) (.input ⟨214,true⟩)) else
    (if v < 71987 then (.side false 13 1 2 16) else (.xor (.input ⟨1460,false⟩) (.input ⟨129,true⟩)))))) else
    (if v < 72252 then
    (if v < 72240 then
    (if v < 71990 then (.bank (.xor (.input ⟨1460,false⟩) (.input ⟨100,false⟩)) (.input ⟨104,false⟩) (.input ⟨1001,true⟩)) else (.conj (.xor (.input ⟨1517,true⟩) (.input ⟨1466,true⟩)) (.input ⟨1915,false⟩))) else
    (if v < 72241 then (.side false 14 0 2 12) else
    (if v < 72244 then (.xor (.input ⟨1534,true⟩) (.input ⟨123,false⟩)) else (.conj (.xor (.input ⟨1544,true⟩) (.input ⟨1569,true⟩)) (.input ⟨1409,true⟩))))) else
    (if v < 72689 then
    (if v < 72688 then (.side false 14 0 2 14) else (.side false 15 0 2 14)) else
    (if v < 72836 then (.bank (.xor (.input ⟨1639,true⟩) (.input ⟨12,false⟩)) (.neg (.input ⟨11,false⟩)) (.input ⟨218,false⟩)) else
    (if v < 72839 then (.side false 15 1 2 16) else (.xor (.input ⟨1670,false⟩) (.input ⟨132,true⟩)))))))

private def part4 (v : Nat) : E :=
  if v < 73688 then
    (if v < 73466 then
    (if v < 73293 then
    (if v < 73287 then
    (if v < 72842 then (.bank (.xor (.input ⟨1670,false⟩) (.input ⟨102,false⟩)) (.input ⟨104,false⟩) (.input ⟨1006,true⟩)) else (.conj (.xor (.input ⟨1727,true⟩) (.input ⟨1676,true⟩)) (.input ⟨1917,false⟩))) else
    (if v < 73288 then (.side false 17 0 1 5) else (.xor (.input ⟨1853,true⟩) (.input ⟨66,false⟩)))) else
    (if v < 73461 then
    (if v < 73460 then (.conj (.xor (.input ⟨1850,true⟩) (.input ⟨1886,false⟩)) (.input ⟨549,true⟩)) else (.side false 17 0 2 9)) else
    (if v < 73462 then (.xor (.input ⟨1848,true⟩) (.input ⟨111,false⟩)) else
    (if v < 73463 then (.bank (.neg (.input ⟨33,false⟩)) (.neg (.xor (.input ⟨1848,true⟩) (.input ⟨41,false⟩))) (.input ⟨377,true⟩)) else (.conj (.xor (.input ⟨1854,true⟩) (.input ⟨1866,true⟩)) (.input ⟨1046,true⟩)))))) else
    (if v < 73473 then
    (if v < 73471 then
    (if v < 73470 then (.xor (.input ⟨1848,true⟩) (.input ⟨117,false⟩)) else (.bank (.input ⟨34,false⟩) (.neg (.xor (.input ⟨1848,true⟩) (.input ⟨41,false⟩))) (.input ⟨384,true⟩))) else
    (if v < 73472 then (.conj (.xor (.input ⟨1855,true⟩) (.input ⟨1867,true⟩)) (.input ⟨1151,false⟩)) else (.side false 17 0 2 10))) else
    (if v < 73498 then
    (if v < 73476 then (.xor (.input ⟨1848,true⟩) (.input ⟨117,false⟩)) else (.conj (.xor (.input ⟨1855,true⟩) (.input ⟨1867,true⟩)) (.input ⟨1202,true⟩))) else
    (if v < 73499 then (.side false 17 0 2 12) else
    (if v < 73502 then (.xor (.input ⟨1848,true⟩) (.input ⟨126,false⟩)) else (.conj (.xor (.input ⟨1857,true⟩) (.input ⟨1869,true⟩)) (.input ⟨1412,true⟩))))))) else
    (if v < 73704 then
    (if v < 73699 then
    (if v < 73690 then
    (if v < 73689 then (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) else (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) else
    (if v < 73691 then (.xor (.input ⟨327,true⟩) (.input ⟨369,true⟩)) else (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)))) else
    (if v < 73701 then
    (if v < 73700 then (.xor (.input ⟨432,true⟩) (.input ⟨465,true⟩)) else (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩))) else
    (if v < 73702 then (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩)) else
    (if v < 73703 then (.xor (.input ⟨422,true⟩) (.input ⟨465,false⟩)) else (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)))))) else
    (if v < 73708 then
    (if v < 73706 then
    (if v < 73705 then (.xor (.input ⟨432,true⟩) (.input ⟨54,false⟩)) else (.xor (.input ⟨422,false⟩) (.input ⟨432,false⟩))) else
    (if v < 73707 then (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩)) else (.xor (.input ⟨465,true⟩) (.input ⟨54,false⟩)))) else
    (if v < 73710 then
    (if v < 73709 then (.xor (.input ⟨537,true⟩) (.input ⟨570,true⟩)) else (.xor (.input ⟨527,true⟩) (.input ⟨17,true⟩))) else
    (if v < 73711 then (.xor (.input ⟨527,true⟩) (.input ⟨56,false⟩)) else
    (if v < 73712 then (.xor (.input ⟨527,true⟩) (.input ⟨570,false⟩)) else (.xor (.input ⟨537,true⟩) (.input ⟨17,true⟩)))))))

private def part5 (v : Nat) : E :=
  if v < 73731 then
    (if v < 73722 then
    (if v < 73717 then
    (if v < 73715 then
    (if v < 73714 then (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩)) else (.xor (.input ⟨527,false⟩) (.input ⟨537,false⟩))) else
    (if v < 73716 then (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) else (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩)))) else
    (if v < 73719 then
    (if v < 73718 then (.xor (.input ⟨642,true⟩) (.input ⟨675,true⟩)) else (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩))) else
    (if v < 73720 then (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩)) else
    (if v < 73721 then (.xor (.input ⟨632,true⟩) (.input ⟨675,false⟩)) else (.xor (.input ⟨642,true⟩) (.input ⟨18,true⟩)))))) else
    (if v < 73726 then
    (if v < 73724 then
    (if v < 73723 then (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩)) else (.xor (.input ⟨632,false⟩) (.input ⟨642,false⟩))) else
    (if v < 73725 then (.xor (.input ⟨675,true⟩) (.input ⟨67,false⟩)) else (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩)))) else
    (if v < 73728 then
    (if v < 73727 then (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) else (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) else
    (if v < 73729 then (.xor (.input ⟨929,true⟩) (.input ⟨979,true⟩)) else
    (if v < 73730 then (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) else (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩))))))) else
    (if v < 73744 then
    (if v < 73735 then
    (if v < 73733 then
    (if v < 73732 then (.xor (.input ⟨921,true⟩) (.input ⟨979,false⟩)) else (.xor (.input ⟨929,true⟩) (.input ⟨20,true⟩))) else
    (if v < 73734 then (.xor (.input ⟨929,true⟩) (.input ⟨104,false⟩)) else (.xor (.input ⟨921,false⟩) (.input ⟨929,false⟩)))) else
    (if v < 73738 then
    (if v < 73737 then (.xor (.input ⟨979,true⟩) (.input ⟨88,true⟩)) else (.xor (.input ⟨1034,true⟩) (.input ⟨1091,true⟩))) else
    (if v < 73739 then (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) else
    (if v < 73743 then (.xor (.input ⟨1027,true⟩) (.input ⟨89,true⟩)) else (.xor (.input ⟨1027,false⟩) (.input ⟨1034,false⟩)))))) else
    (if v < 73750 then
    (if v < 73747 then
    (if v < 73746 then (.xor (.input ⟨1091,true⟩) (.input ⟨89,true⟩)) else (.xor (.input ⟨1139,true⟩) (.input ⟨1196,true⟩))) else
    (if v < 73748 then (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) else
    (if v < 73749 then (.xor (.input ⟨1132,true⟩) (.input ⟨90,true⟩)) else (.xor (.input ⟨1132,true⟩) (.input ⟨1196,false⟩))))) else
    (if v < 73752 then
    (if v < 73751 then (.xor (.input ⟨1139,true⟩) (.input ⟨22,true⟩)) else (.xor (.input ⟨1139,true⟩) (.input ⟨117,false⟩))) else
    (if v < 73753 then (.xor (.input ⟨1132,false⟩) (.input ⟨1139,false⟩)) else
    (if v < 73754 then (.xor (.input ⟨1196,true⟩) (.input ⟨90,true⟩)) else (.xor (.input ⟨1196,true⟩) (.input ⟨117,false⟩)))))))

private def part6 (v : Nat) : E :=
  if v < 73773 then
    (if v < 73764 then
    (if v < 73759 then
    (if v < 73757 then
    (if v < 73756 then (.xor (.input ⟨1244,true⟩) (.input ⟨1301,true⟩)) else (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩))) else
    (if v < 73758 then (.xor (.input ⟨1237,true⟩) (.input ⟨91,true⟩)) else (.xor (.input ⟨1237,true⟩) (.input ⟨1301,false⟩)))) else
    (if v < 73761 then
    (if v < 73760 then (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) else (.xor (.input ⟨1244,true⟩) (.input ⟨122,false⟩))) else
    (if v < 73762 then (.xor (.input ⟨1237,false⟩) (.input ⟨1244,false⟩)) else
    (if v < 73763 then (.xor (.input ⟨1301,true⟩) (.input ⟨91,true⟩)) else (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩)))))) else
    (if v < 73768 then
    (if v < 73766 then
    (if v < 73765 then (.xor (.input ⟨1349,true⟩) (.input ⟨1406,true⟩)) else (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩))) else
    (if v < 73767 then (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩)) else (.xor (.input ⟨1342,true⟩) (.input ⟨1406,false⟩)))) else
    (if v < 73770 then
    (if v < 73769 then (.xor (.input ⟨1349,true⟩) (.input ⟨24,true⟩)) else (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))) else
    (if v < 73771 then (.xor (.input ⟨1342,false⟩) (.input ⟨1349,false⟩)) else
    (if v < 73772 then (.xor (.input ⟨1406,true⟩) (.input ⟨92,true⟩)) else (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))))))) else
    (if v < 73782 then
    (if v < 73777 then
    (if v < 73775 then
    (if v < 73774 then (.xor (.input ⟨1454,true⟩) (.input ⟨1511,true⟩)) else (.xor (.input ⟨1447,true⟩) (.input ⟨25,true⟩))) else
    (if v < 73776 then (.xor (.input ⟨1447,true⟩) (.input ⟨93,true⟩)) else (.xor (.input ⟨1447,true⟩) (.input ⟨1511,false⟩)))) else
    (if v < 73779 then
    (if v < 73778 then (.xor (.input ⟨1454,true⟩) (.input ⟨25,true⟩)) else (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) else
    (if v < 73780 then (.xor (.input ⟨1447,false⟩) (.input ⟨1454,false⟩)) else
    (if v < 73781 then (.xor (.input ⟨1511,true⟩) (.input ⟨93,true⟩)) else (.xor (.input ⟨1511,true⟩) (.input ⟨129,false⟩)))))) else
    (if v < 73786 then
    (if v < 73784 then
    (if v < 73783 then (.xor (.input ⟨1559,true⟩) (.input ⟨1616,true⟩)) else (.xor (.input ⟨1552,true⟩) (.input ⟨26,true⟩))) else
    (if v < 73785 then (.xor (.input ⟨1552,true⟩) (.input ⟨94,true⟩)) else (.xor (.input ⟨1552,true⟩) (.input ⟨1616,false⟩)))) else
    (if v < 73788 then
    (if v < 73787 then (.xor (.input ⟨1559,true⟩) (.input ⟨26,true⟩)) else (.xor (.input ⟨1559,true⟩) (.input ⟨131,false⟩))) else
    (if v < 73789 then (.xor (.input ⟨1552,false⟩) (.input ⟨1559,false⟩)) else
    (if v < 73790 then (.xor (.input ⟨1616,true⟩) (.input ⟨94,true⟩)) else (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩)))))))

private def part7 (v : Nat) : E :=
  if v < 73828 then
    (if v < 73807 then
    (if v < 73798 then
    (if v < 73796 then
    (if v < 73795 then (.xor (.input ⟨1657,true⟩) (.input ⟨1721,false⟩)) else (.xor (.input ⟨1664,true⟩) (.input ⟨27,true⟩))) else
    (if v < 73797 then (.xor (.input ⟨1664,true⟩) (.input ⟨132,false⟩)) else (.xor (.input ⟨1657,false⟩) (.input ⟨1664,false⟩)))) else
    (if v < 73800 then
    (if v < 73799 then (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) else (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) else
    (if v < 73801 then (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) else
    (if v < 73806 then (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.input ⟨827,false⟩)))))) else
    (if v < 73813 then
    (if v < 73809 then
    (if v < 73808 then (.xor (.input ⟨136,false⟩) (.input ⟨145,false⟩)) else (.xor (.input ⟨406,false⟩) (.input ⟨409,false⟩))) else
    (if v < 73811 then (.conj (.xor (.input ⟨136,false⟩) (.input ⟨145,false⟩)) (.xor (.input ⟨406,false⟩) (.input ⟨409,false⟩))) else (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨422,true⟩))) (.input ⟨1,true⟩)))) else
    (if v < 73824 then
    (if v < 73823 then (.xor (.input ⟨406,false⟩) (.input ⟨419,false⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.neg (.xor (.input ⟨527,true⟩) (.input ⟨56,false⟩))) (.input ⟨828,false⟩))) else
    (if v < 73826 then (.xor (.input ⟨148,false⟩) (.input ⟨157,false⟩)) else
    (if v < 73827 then (.conj (.xor (.input ⟨148,false⟩) (.input ⟨157,false⟩)) (.xor (.input ⟨511,false⟩) (.input ⟨514,false⟩))) else (.xor (.input ⟨187,true⟩) (.input ⟨527,true⟩))))))) else
    (if v < 73959 then
    (if v < 73833 then
    (if v < 73830 then
    (if v < 73829 then (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨527,true⟩))) (.input ⟨2,true⟩)) else (.bank (.neg (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1850,true⟩))) else
    (if v < 73831 then (.xor (.input ⟨511,false⟩) (.input ⟨524,false⟩)) else (.conj (.xor (.input ⟨148,false⟩) (.input ⟨157,false⟩)) (.xor (.input ⟨511,false⟩) (.input ⟨524,false⟩))))) else
    (if v < 73890 then
    (if v < 73859 then (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨537,true⟩))) (.input ⟨2,true⟩)) else (.xor (.input ⟨721,false⟩) (.input ⟨734,false⟩))) else
    (if v < 73907 then (.xor (.input ⟨180,true⟩) (.input ⟨202,false⟩)) else
    (if v < 73947 then (.xor (.input ⟨181,true⟩) (.input ⟨208,false⟩)) else (.xor (.input ⟨1428,false⟩) (.input ⟨1441,false⟩)))))) else
    (if v < 74007 then
    (if v < 73975 then
    (if v < 73964 then (.xor (.input ⟨1533,false⟩) (.input ⟨1539,false⟩)) else (.xor (.input ⟨1533,false⟩) (.input ⟨1546,false⟩))) else
    (if v < 73987 then (.xor (.input ⟨185,true⟩) (.input ⟨222,false⟩)) else
    (if v < 73992 then (.xor (.input ⟨1644,false⟩) (.input ⟨1651,false⟩)) else (.xor (.input ⟨186,true⟩) (.input ⟨223,false⟩))))) else
    (if v < 74015 then
    (if v < 74008 then (.conj (.input ⟨136,false⟩) (.xor (.input ⟨406,false⟩) (.input ⟨419,false⟩))) else (.xor (.input ⟨432,true⟩) (.input ⟨1,true⟩))) else
    (if v < 74016 then (.conj (.input ⟨148,false⟩) (.xor (.input ⟨511,false⟩) (.input ⟨524,false⟩))) else
    (if v < 74074 then (.xor (.input ⟨537,true⟩) (.input ⟨2,true⟩)) else (.bank (.neg (.xor (.input ⟨1552,true⟩) (.input ⟨94,true⟩))) (.neg (.input ⟨5,false⟩)) (.input ⟨836,true⟩)))))))

private def part8 (v : Nat) : E :=
  if v < 74832 then
    (if v < 74687 then
    (if v < 74087 then
    (if v < 74077 then
    (if v < 74076 then (.conj (.input ⟨184,true⟩) (.xor (.input ⟨1533,false⟩) (.input ⟨1539,false⟩))) else (.xor (.input ⟨1552,true⟩) (.input ⟨11,true⟩))) else
    (if v < 74078 then (.conj (.input ⟨184,true⟩) (.xor (.input ⟨1533,false⟩) (.input ⟨1546,false⟩))) else (.xor (.input ⟨1559,true⟩) (.input ⟨11,true⟩)))) else
    (if v < 74089 then
    (if v < 74088 then (.bank (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨837,true⟩)) else (.conj (.input ⟨185,true⟩) (.xor (.input ⟨1644,false⟩) (.input ⟨1651,false⟩)))) else
    (if v < 74202 then (.xor (.input ⟨1721,true⟩) (.input ⟨12,true⟩)) else
    (if v < 74245 then (.xor (.input ⟨525,true⟩) (.input ⟨549,false⟩)) else (.xor (.input ⟨319,true⟩) (.input ⟨361,true⟩)))))) else
    (if v < 74737 then
    (if v < 74720 then
    (if v < 74719 then (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨537,true⟩) (.input ⟨17,true⟩)) (.input ⟨237,false⟩)) else (.xor (.input ⟨423,true⟩) (.input ⟨456,true⟩))) else
    (if v < 74736 then (.xor (.input ⟨917,true⟩) (.input ⟨933,false⟩)) else (.xor (.input ⟨424,true⟩) (.input ⟨457,true⟩)))) else
    (if v < 74771 then
    (if v < 74754 then (.xor (.input ⟨1023,true⟩) (.input ⟨1050,false⟩)) else (.xor (.input ⟨1128,true⟩) (.input ⟨1155,false⟩))) else
    (if v < 74776 then (.xor (.input ⟨1233,true⟩) (.input ⟨1260,false⟩)) else
    (if v < 74781 then (.xor (.input ⟨1233,true⟩) (.input ⟨1267,false⟩)) else (.xor (.input ⟨1260,false⟩) (.input ⟨1267,false⟩))))))) else
    (if v < 74896 then
    (if v < 74855 then
    (if v < 74853 then
    (if v < 74849 then (.xor (.input ⟨1575,false⟩) (.input ⟨1582,false⟩)) else (.xor (.input ⟨1680,false⟩) (.input ⟨1687,false⟩))) else
    (if v < 74854 then (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨248,false⟩)) else (.bank (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.input ⟨861,true⟩)))) else
    (if v < 74857 then
    (if v < 74856 then (.xor (.input ⟨431,true⟩) (.input ⟨464,true⟩)) else (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩))) else
    (if v < 74859 then (.conj (.xor (.input ⟨431,true⟩) (.input ⟨464,true⟩)) (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩))) else
    (if v < 74866 then (.xor (.neg (.xor (.input ⟨422,true⟩) (.input ⟨1762,true⟩))) (.input ⟨53,true⟩)) else (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨527,true⟩) (.input ⟨17,true⟩)) (.input ⟨237,false⟩)))))) else
    (if v < 74910 then
    (if v < 74899 then
    (if v < 74898 then (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.input ⟨240,false⟩)) else (.conj (.xor (.input ⟨423,true⟩) (.input ⟨474,false⟩)) (.xor (.input ⟨917,true⟩) (.input ⟨933,false⟩)))) else
    (if v < 74900 then (.xor (.input ⟨432,true⟩) (.input ⟨921,true⟩)) else (.xor (.neg (.xor (.input ⟨432,true⟩) (.input ⟨921,true⟩))) (.input ⟨45,true⟩)))) else
    (if v < 74912 then
    (if v < 74911 then (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.input ⟨241,false⟩)) else (.xor (.input ⟨424,true⟩) (.input ⟨482,false⟩))) else
    (if v < 74914 then (.conj (.xor (.input ⟨424,true⟩) (.input ⟨482,false⟩)) (.xor (.input ⟨1023,true⟩) (.input ⟨1050,false⟩))) else
    (if v < 74924 then (.xor (.neg (.xor (.input ⟨432,true⟩) (.input ⟨1027,true⟩))) (.input ⟨46,true⟩)) else (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.input ⟨242,false⟩)))))))

private def part9 (v : Nat) : E :=
  if v < 75138 then
    (if v < 75009 then
    (if v < 74958 then
    (if v < 74928 then
    (if v < 74926 then (.xor (.input ⟨425,true⟩) (.input ⟨489,false⟩)) else (.conj (.xor (.input ⟨425,true⟩) (.input ⟨489,false⟩)) (.xor (.input ⟨1128,true⟩) (.input ⟨1155,false⟩)))) else
    (if v < 74957 then (.xor (.neg (.xor (.input ⟨432,true⟩) (.input ⟨1132,true⟩))) (.input ⟨47,true⟩)) else (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨1349,true⟩) (.input ⟨24,true⟩)) (.input ⟨244,false⟩)))) else
    (if v < 74960 then
    (if v < 74959 then (.bank (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))) (.neg (.xor (.input ⟨432,true⟩) (.input ⟨54,false⟩))) (.input ⟨1880,true⟩)) else (.conj (.xor (.input ⟨427,true⟩) (.input ⟨500,false⟩)) (.xor (.input ⟨1338,true⟩) (.input ⟨1372,false⟩)))) else
    (if v < 74961 then (.xor (.input ⟨432,true⟩) (.input ⟨1349,true⟩)) else
    (if v < 75008 then (.xor (.neg (.xor (.input ⟨432,true⟩) (.input ⟨1349,true⟩))) (.input ⟨49,true⟩)) else (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨248,false⟩)))))) else
    (if v < 75041 then
    (if v < 75012 then
    (if v < 75010 then (.xor (.input ⟨431,true⟩) (.input ⟨510,false⟩)) else (.conj (.xor (.input ⟨431,true⟩) (.input ⟨510,false⟩)) (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩)))) else
    (if v < 75037 then (.xor (.neg (.xor (.input ⟨432,true⟩) (.input ⟨1762,true⟩))) (.input ⟨53,true⟩)) else (.xor (.input ⟨445,false⟩) (.input ⟨455,false⟩)))) else
    (if v < 75135 then
    (if v < 75042 then (.conj (.xor (.input ⟨445,false⟩) (.input ⟨455,false⟩)) (.input ⟨736,true⟩)) else (.xor (.input ⟨465,true⟩) (.input ⟨43,true⟩))) else
    (if v < 75136 then (.bank (.neg (.xor (.input ⟨1559,true⟩) (.input ⟨131,false⟩))) (.neg (.xor (.input ⟨465,true⟩) (.input ⟨54,false⟩))) (.input ⟨1882,true⟩)) else
    (if v < 75137 then (.conj (.xor (.input ⟨462,true⟩) (.input ⟨507,false⟩)) (.xor (.input ⟨1548,true⟩) (.input ⟨1582,false⟩))) else (.xor (.input ⟨465,true⟩) (.input ⟨1559,true⟩))))))) else
    (if v < 75363 then
    (if v < 75247 then
    (if v < 75220 then
    (if v < 75203 then (.xor (.neg (.xor (.input ⟨465,true⟩) (.input ⟨1559,true⟩))) (.input ⟨51,true⟩)) else (.xor (.input ⟨1024,true⟩) (.input ⟨1060,false⟩))) else
    (if v < 75237 then (.xor (.input ⟨1129,true⟩) (.input ⟨1165,false⟩)) else (.xor (.input ⟨1234,true⟩) (.input ⟨1270,false⟩)))) else
    (if v < 75298 then
    (if v < 75271 then (.xor (.input ⟨1270,false⟩) (.input ⟨1277,false⟩)) else (.xor (.input ⟨1444,true⟩) (.input ⟨1480,false⟩))) else
    (if v < 75315 then (.xor (.input ⟨1585,false⟩) (.input ⟨1592,false⟩)) else
    (if v < 75322 then (.xor (.input ⟨1690,false⟩) (.input ⟨1697,false⟩)) else (.xor (.input ⟨1759,true⟩) (.input ⟨1795,false⟩)))))) else
    (if v < 75566 then
    (if v < 75563 then
    (if v < 75377 then (.xor (.input ⟨529,true⟩) (.input ⟨587,false⟩)) else (.xor (.input ⟨530,true⟩) (.input ⟨594,false⟩))) else
    (if v < 75564 then (.bank (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) (.xor (.input ⟨1511,true⟩) (.input ⟨93,true⟩)) (.input ⟨868,false⟩)) else
    (if v < 75565 then (.bank (.neg (.xor (.input ⟨1511,true⟩) (.input ⟨129,false⟩))) (.neg (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩))) (.input ⟨1891,true⟩)) else (.conj (.xor (.input ⟨566,true⟩) (.input ⟨609,false⟩)) (.xor (.input ⟨1480,false⟩) (.input ⟨1487,false⟩)))))) else
    (if v < 75627 then
    (if v < 75567 then (.xor (.input ⟨570,true⟩) (.input ⟨1511,true⟩)) else (.xor (.neg (.xor (.input ⟨570,true⟩) (.input ⟨1511,true⟩))) (.input ⟨62,true⟩))) else
    (if v < 75628 then (.xor (.input ⟨634,true⟩) (.input ⟨667,true⟩)) else
    (if v < 75637 then (.xor (.input ⟨1025,true⟩) (.input ⟨1069,false⟩)) else (.bank (.xor (.input ⟨1091,true⟩) (.input ⟨89,true⟩)) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨873,true⟩)))))))

private def part10 (v : Nat) : E :=
  if v < 75683 then
    (if v < 75662 then
    (if v < 75643 then
    (if v < 75641 then
    (if v < 75639 then (.xor (.input ⟨1069,false⟩) (.input ⟨1076,false⟩)) else (.conj (.xor (.input ⟨634,true⟩) (.input ⟨667,true⟩)) (.xor (.input ⟨1069,false⟩) (.input ⟨1076,false⟩)))) else
    (if v < 75642 then (.xor (.neg (.xor (.input ⟨632,true⟩) (.input ⟨1091,true⟩))) (.input ⟨69,true⟩)) else (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.input ⟨263,false⟩)))) else
    (if v < 75645 then
    (if v < 75644 then (.bank (.neg (.xor (.input ⟨1132,true⟩) (.input ⟨90,true⟩))) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨874,true⟩)) else (.xor (.input ⟨635,true⟩) (.input ⟨668,true⟩))) else
    (if v < 75646 then (.xor (.input ⟨1130,true⟩) (.input ⟨1174,false⟩)) else
    (if v < 75648 then (.conj (.xor (.input ⟨635,true⟩) (.input ⟨668,true⟩)) (.xor (.input ⟨1130,true⟩) (.input ⟨1174,false⟩))) else (.xor (.neg (.xor (.input ⟨632,true⟩) (.input ⟨1132,true⟩))) (.input ⟨70,true⟩)))))) else
    (if v < 75678 then
    (if v < 75676 then
    (if v < 75672 then (.xor (.input ⟨1235,true⟩) (.input ⟨1279,false⟩)) else (.xor (.input ⟨1279,false⟩) (.input ⟨1286,false⟩))) else
    (if v < 75677 then (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.input ⟨265,false⟩)) else (.bank (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩))) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨876,true⟩)))) else
    (if v < 75680 then
    (if v < 75679 then (.xor (.input ⟨637,true⟩) (.input ⟨670,true⟩)) else (.xor (.input ⟨1340,true⟩) (.input ⟨1384,false⟩))) else
    (if v < 75681 then (.conj (.xor (.input ⟨637,true⟩) (.input ⟨670,true⟩)) (.xor (.input ⟨1340,true⟩) (.input ⟨1384,false⟩))) else
    (if v < 75682 then (.xor (.input ⟨632,true⟩) (.input ⟨1342,true⟩)) else (.xor (.neg (.xor (.input ⟨632,true⟩) (.input ⟨1342,true⟩))) (.input ⟨72,true⟩))))))) else
    (if v < 75692 then
    (if v < 75687 then
    (if v < 75685 then
    (if v < 75684 then (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.xor (.input ⟨1349,true⟩) (.input ⟨24,true⟩)) (.input ⟨265,false⟩)) else (.xor (.input ⟨1340,true⟩) (.input ⟨1391,false⟩))) else
    (if v < 75686 then (.conj (.xor (.input ⟨637,true⟩) (.input ⟨670,true⟩)) (.xor (.input ⟨1340,true⟩) (.input ⟨1391,false⟩))) else (.xor (.input ⟨632,true⟩) (.input ⟨1349,true⟩)))) else
    (if v < 75689 then
    (if v < 75688 then (.xor (.neg (.xor (.input ⟨632,true⟩) (.input ⟨1349,true⟩))) (.input ⟨72,true⟩)) else (.bank (.xor (.input ⟨1406,true⟩) (.input ⟨92,true⟩)) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨876,true⟩))) else
    (if v < 75690 then (.xor (.input ⟨1384,false⟩) (.input ⟨1391,false⟩)) else
    (if v < 75691 then (.conj (.xor (.input ⟨637,true⟩) (.input ⟨670,true⟩)) (.xor (.input ⟨1384,false⟩) (.input ⟨1391,false⟩))) else (.xor (.input ⟨632,true⟩) (.input ⟨1406,true⟩)))))) else
    (if v < 75697 then
    (if v < 75694 then
    (if v < 75693 then (.xor (.neg (.xor (.input ⟨632,true⟩) (.input ⟨1406,true⟩))) (.input ⟨72,true⟩)) else (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.xor (.input ⟨1447,true⟩) (.input ⟨25,true⟩)) (.input ⟨266,false⟩))) else
    (if v < 75696 then (.bank (.neg (.xor (.input ⟨1447,true⟩) (.input ⟨93,true⟩))) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨877,true⟩)) else (.xor (.input ⟨1445,true⟩) (.input ⟨1489,false⟩)))) else
    (if v < 75699 then
    (if v < 75698 then (.conj (.xor (.input ⟨638,true⟩) (.input ⟨671,true⟩)) (.xor (.input ⟨1445,true⟩) (.input ⟨1489,false⟩))) else (.xor (.input ⟨632,true⟩) (.input ⟨1447,true⟩))) else
    (if v < 75701 then (.xor (.neg (.xor (.input ⟨632,true⟩) (.input ⟨1447,true⟩))) (.input ⟨73,true⟩)) else
    (if v < 75705 then (.xor (.input ⟨1445,true⟩) (.input ⟨1496,false⟩)) else (.bank (.xor (.input ⟨1511,true⟩) (.input ⟨93,true⟩)) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨877,true⟩)))))))

private def part11 (v : Nat) : E :=
  if v < 75818 then
    (if v < 75736 then
    (if v < 75712 then
    (if v < 75708 then
    (if v < 75707 then (.xor (.input ⟨1489,false⟩) (.input ⟨1496,false⟩)) else (.conj (.xor (.input ⟨638,true⟩) (.input ⟨671,true⟩)) (.xor (.input ⟨1489,false⟩) (.input ⟨1496,false⟩)))) else
    (if v < 75709 then (.xor (.input ⟨632,true⟩) (.input ⟨1511,true⟩)) else (.xor (.neg (.xor (.input ⟨632,true⟩) (.input ⟨1511,true⟩))) (.input ⟨73,true⟩)))) else
    (if v < 75729 then
    (if v < 75723 then (.xor (.input ⟨639,true⟩) (.input ⟨672,true⟩)) else (.xor (.input ⟨1594,false⟩) (.input ⟨1601,false⟩))) else
    (if v < 75734 then (.xor (.input ⟨640,true⟩) (.input ⟨673,true⟩)) else
    (if v < 75735 then (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.xor (.input ⟨1664,true⟩) (.input ⟨27,true⟩)) (.input ⟨268,false⟩)) else (.xor (.input ⟨1655,true⟩) (.input ⟨1706,false⟩)))))) else
    (if v < 75776 then
    (if v < 75740 then
    (if v < 75738 then (.conj (.xor (.input ⟨640,true⟩) (.input ⟨673,true⟩)) (.xor (.input ⟨1655,true⟩) (.input ⟨1706,false⟩))) else (.xor (.neg (.xor (.input ⟨632,true⟩) (.input ⟨1664,true⟩))) (.input ⟨75,true⟩))) else
    (if v < 75747 then (.xor (.input ⟨1699,false⟩) (.input ⟨1706,false⟩)) else (.xor (.input ⟨1760,true⟩) (.input ⟨1804,false⟩)))) else
    (if v < 75791 then
    (if v < 75789 then (.xor (.input ⟨634,true⟩) (.input ⟨692,false⟩)) else (.bank (.xor (.input ⟨642,true⟩) (.input ⟨18,true⟩)) (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.input ⟨263,false⟩))) else
    (if v < 75792 then (.conj (.xor (.input ⟨635,true⟩) (.input ⟨699,false⟩)) (.xor (.input ⟨1130,true⟩) (.input ⟨1174,false⟩))) else
    (if v < 75793 then (.xor (.input ⟨642,true⟩) (.input ⟨1132,true⟩)) else (.xor (.neg (.xor (.input ⟨642,true⟩) (.input ⟨1132,true⟩))) (.input ⟨70,true⟩))))))) else
    (if v < 75866 then
    (if v < 75830 then
    (if v < 75828 then
    (if v < 75827 then (.xor (.input ⟨637,true⟩) (.input ⟨710,false⟩)) else (.bank (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.input ⟨1899,true⟩))) else
    (if v < 75829 then (.conj (.xor (.input ⟨637,true⟩) (.input ⟨710,false⟩)) (.xor (.input ⟨1384,false⟩) (.input ⟨1391,false⟩))) else (.xor (.input ⟨642,true⟩) (.input ⟨1406,true⟩)))) else
    (if v < 75860 then
    (if v < 75832 then (.xor (.neg (.xor (.input ⟨642,true⟩) (.input ⟨1406,true⟩))) (.input ⟨72,true⟩)) else (.xor (.input ⟨638,true⟩) (.input ⟨714,false⟩))) else
    (if v < 75864 then (.xor (.input ⟨640,true⟩) (.input ⟨719,false⟩)) else
    (if v < 75865 then (.bank (.xor (.input ⟨642,true⟩) (.input ⟨18,true⟩)) (.xor (.input ⟨1664,true⟩) (.input ⟨27,true⟩)) (.input ⟨268,false⟩)) else (.bank (.neg (.xor (.input ⟨1664,true⟩) (.input ⟨132,false⟩))) (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.input ⟨1902,true⟩)))))) else
    (if v < 76020 then
    (if v < 75868 then
    (if v < 75867 then (.conj (.xor (.input ⟨640,true⟩) (.input ⟨719,false⟩)) (.xor (.input ⟨1655,true⟩) (.input ⟨1706,false⟩))) else (.xor (.input ⟨642,true⟩) (.input ⟨1664,true⟩))) else
    (if v < 75874 then (.xor (.neg (.xor (.input ⟨642,true⟩) (.input ⟨1664,true⟩))) (.input ⟨75,true⟩)) else
    (if v < 76008 then (.xor (.input ⟨641,true⟩) (.input ⟨720,false⟩)) else (.xor (.input ⟨738,true⟩) (.input ⟨789,false⟩))))) else
    (if v < 76042 then
    (if v < 76041 then (.xor (.input ⟨963,false⟩) (.input ⟨971,false⟩)) else (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.input ⟨272,false⟩))) else
    (if v < 76043 then (.xor (.input ⟨740,true⟩) (.input ⟨804,false⟩)) else
    (if v < 76044 then (.xor (.input ⟨1131,true⟩) (.input ⟨1182,false⟩)) else (.conj (.xor (.input ⟨740,true⟩) (.input ⟨804,false⟩)) (.xor (.input ⟨1131,true⟩) (.input ⟨1182,false⟩))))))))

private def part12 (v : Nat) : E :=
  if v < 76103 then
    (if v < 76083 then
    (if v < 76060 then
    (if v < 76058 then
    (if v < 76054 then (.xor (.neg (.xor (.input ⟨747,true⟩) (.input ⟨1132,true⟩))) (.input ⟨80,true⟩)) else (.xor (.input ⟨1182,false⟩) (.input ⟨1189,false⟩))) else
    (if v < 76059 then (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.input ⟨273,false⟩)) else (.xor (.input ⟨741,true⟩) (.input ⟨810,false⟩)))) else
    (if v < 76063 then
    (if v < 76061 then (.xor (.input ⟨1236,true⟩) (.input ⟨1287,false⟩)) else (.conj (.xor (.input ⟨741,true⟩) (.input ⟨810,false⟩)) (.xor (.input ⟨1236,true⟩) (.input ⟨1287,false⟩)))) else
    (if v < 76071 then (.xor (.neg (.xor (.input ⟨747,true⟩) (.input ⟨1237,true⟩))) (.input ⟨81,true⟩)) else
    (if v < 76076 then (.xor (.input ⟨1287,false⟩) (.input ⟨1294,false⟩)) else (.xor (.input ⟨742,true⟩) (.input ⟨815,false⟩)))))) else
    (if v < 76098 then
    (if v < 76093 then
    (if v < 76088 then (.xor (.input ⟨1341,true⟩) (.input ⟨1399,false⟩)) else (.xor (.input ⟨1392,false⟩) (.input ⟨1399,false⟩))) else
    (if v < 76094 then (.xor (.input ⟨743,true⟩) (.input ⟨819,false⟩)) else (.xor (.input ⟨1446,true⟩) (.input ⟨1497,false⟩)))) else
    (if v < 76100 then
    (if v < 76099 then (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.xor (.input ⟨1454,true⟩) (.input ⟨25,true⟩)) (.input ⟨275,false⟩)) else (.bank (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1908,true⟩))) else
    (if v < 76101 then (.xor (.input ⟨1446,true⟩) (.input ⟨1504,false⟩)) else
    (if v < 76102 then (.conj (.xor (.input ⟨743,true⟩) (.input ⟨819,false⟩)) (.xor (.input ⟨1446,true⟩) (.input ⟨1504,false⟩))) else (.xor (.input ⟨747,true⟩) (.input ⟨1454,true⟩))))))) else
    (if v < 76176 then
    (if v < 76127 then
    (if v < 76110 then
    (if v < 76105 then (.xor (.neg (.xor (.input ⟨747,true⟩) (.input ⟨1454,true⟩))) (.input ⟨83,true⟩)) else (.xor (.input ⟨1497,false⟩) (.input ⟨1504,false⟩))) else
    (if v < 76122 then (.xor (.input ⟨744,true⟩) (.input ⟨822,false⟩)) else (.xor (.input ⟨1602,false⟩) (.input ⟨1609,false⟩)))) else
    (if v < 76145 then
    (if v < 76139 then (.xor (.input ⟨745,true⟩) (.input ⟨824,false⟩)) else (.xor (.input ⟨1707,false⟩) (.input ⟨1714,false⟩))) else
    (if v < 76160 then (.xor (.input ⟨1761,true⟩) (.input ⟨1812,false⟩)) else
    (if v < 76161 then (.conj (.input ⟨738,true⟩) (.xor (.input ⟨963,false⟩) (.input ⟨971,false⟩))) else (.xor (.input ⟨979,true⟩) (.input ⟨78,true⟩)))))) else
    (if v < 76180 then
    (if v < 76178 then
    (if v < 76177 then (.conj (.input ⟨740,true⟩) (.xor (.input ⟨1182,false⟩) (.input ⟨1189,false⟩))) else (.xor (.input ⟨1196,true⟩) (.input ⟨80,true⟩))) else
    (if v < 76179 then (.bank (.neg (.input ⟨19,true⟩)) (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.input ⟨273,false⟩)) else (.conj (.input ⟨741,true⟩) (.xor (.input ⟨1236,true⟩) (.input ⟨1287,false⟩))))) else
    (if v < 76185 then
    (if v < 76184 then (.xor (.input ⟨1237,true⟩) (.input ⟨81,true⟩)) else (.conj (.input ⟨741,true⟩) (.xor (.input ⟨1287,false⟩) (.input ⟨1294,false⟩)))) else
    (if v < 76192 then (.xor (.input ⟨1301,true⟩) (.input ⟨81,true⟩)) else
    (if v < 76193 then (.conj (.input ⟨742,true⟩) (.xor (.input ⟨1392,false⟩) (.input ⟨1399,false⟩))) else (.xor (.input ⟨1406,true⟩) (.input ⟨82,true⟩)))))))

private def part13 (v : Nat) : E :=
  if v < 76332 then
    (if v < 76298 then
    (if v < 76198 then
    (if v < 76196 then
    (if v < 76195 then (.bank (.neg (.input ⟨19,true⟩)) (.xor (.input ⟨1447,true⟩) (.input ⟨25,true⟩)) (.input ⟨275,false⟩)) else (.conj (.input ⟨743,true⟩) (.xor (.input ⟨1446,true⟩) (.input ⟨1497,false⟩)))) else
    (if v < 76197 then (.xor (.input ⟨1447,true⟩) (.input ⟨83,true⟩)) else (.bank (.neg (.input ⟨19,true⟩)) (.xor (.input ⟨1454,true⟩) (.input ⟨25,true⟩)) (.input ⟨275,false⟩)))) else
    (if v < 76218 then
    (if v < 76199 then (.conj (.input ⟨743,true⟩) (.xor (.input ⟨1446,true⟩) (.input ⟨1504,false⟩))) else (.xor (.input ⟨1454,true⟩) (.input ⟨83,true⟩))) else
    (if v < 76219 then (.bank (.neg (.input ⟨19,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨278,false⟩)) else
    (if v < 76220 then (.conj (.input ⟨746,true⟩) (.xor (.input ⟨1761,true⟩) (.input ⟨1812,false⟩))) else (.xor (.input ⟨1762,true⟩) (.input ⟨86,true⟩)))))) else
    (if v < 76322 then
    (if v < 76320 then
    (if v < 76315 then (.xor (.input ⟨922,true⟩) (.input ⟨972,true⟩)) else (.xor (.input ⟨923,true⟩) (.input ⟨973,true⟩))) else
    (if v < 76321 then (.bank (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) (.input ⟨281,false⟩)) else (.xor (.input ⟨1238,true⟩) (.input ⟨1307,false⟩)))) else
    (if v < 76324 then
    (if v < 76323 then (.conj (.xor (.input ⟨923,true⟩) (.input ⟨973,true⟩)) (.xor (.input ⟨1238,true⟩) (.input ⟨1307,false⟩))) else (.xor (.input ⟨921,true⟩) (.input ⟨1244,true⟩))) else
    (if v < 76330 then (.xor (.neg (.xor (.input ⟨921,true⟩) (.input ⟨1244,true⟩))) (.input ⟨98,true⟩)) else
    (if v < 76331 then (.bank (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.input ⟨282,false⟩)) else (.bank (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩))) (.neg (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩))) (.input ⟨884,true⟩))))))) else
    (if v < 76355 then
    (if v < 76337 then
    (if v < 76335 then
    (if v < 76334 then (.xor (.input ⟨924,true⟩) (.input ⟨974,true⟩)) else (.conj (.xor (.input ⟨924,true⟩) (.input ⟨974,true⟩)) (.xor (.input ⟨1343,true⟩) (.input ⟨1400,true⟩)))) else
    (if v < 76336 then (.xor (.input ⟨921,true⟩) (.input ⟨1342,true⟩)) else (.xor (.neg (.xor (.input ⟨921,true⟩) (.input ⟨1342,true⟩))) (.input ⟨99,true⟩)))) else
    (if v < 76340 then
    (if v < 76339 then (.bank (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.xor (.input ⟨1349,true⟩) (.input ⟨24,true⟩)) (.input ⟨282,false⟩)) else (.conj (.xor (.input ⟨924,true⟩) (.input ⟨974,true⟩)) (.xor (.input ⟨1343,true⟩) (.input ⟨1412,false⟩)))) else
    (if v < 76341 then (.xor (.input ⟨921,true⟩) (.input ⟨1349,true⟩)) else
    (if v < 76349 then (.xor (.neg (.xor (.input ⟨921,true⟩) (.input ⟨1349,true⟩))) (.input ⟨99,true⟩)) else (.xor (.input ⟨925,true⟩) (.input ⟨975,true⟩)))))) else
    (if v < 76402 then
    (if v < 76399 then
    (if v < 76398 then (.xor (.input ⟨1448,true⟩) (.input ⟨1517,false⟩)) else (.bank (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨286,false⟩))) else
    (if v < 76400 then (.bank (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.neg (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩))) (.input ⟨888,true⟩)) else
    (if v < 76401 then (.xor (.input ⟨928,true⟩) (.input ⟨978,true⟩)) else (.xor (.input ⟨1763,true⟩) (.input ⟨1820,true⟩))))) else
    (if v < 76404 then
    (if v < 76403 then (.conj (.xor (.input ⟨928,true⟩) (.input ⟨978,true⟩)) (.xor (.input ⟨1763,true⟩) (.input ⟨1820,true⟩))) else (.xor (.input ⟨921,true⟩) (.input ⟨1762,true⟩))) else
    (if v < 76408 then (.xor (.neg (.xor (.input ⟨921,true⟩) (.input ⟨1762,true⟩))) (.input ⟨103,true⟩)) else
    (if v < 76409 then (.bank (.neg (.input ⟨96,true⟩)) (.neg (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩))) (.input ⟨888,true⟩)) else (.conj (.xor (.input ⟨928,true⟩) (.input ⟨978,true⟩)) (.input ⟨1820,true⟩)))))))

private def part14 (v : Nat) : E :=
  if v < 76698 then
    (if v < 76629 then
    (if v < 76619 then
    (if v < 76613 then
    (if v < 76609 then (.xor (.input ⟨921,true⟩) (.input ⟨103,true⟩)) else (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.xor (.input ⟨1139,true⟩) (.input ⟨22,true⟩)) (.input ⟨287,false⟩))) else
    (if v < 76618 then (.xor (.input ⟨1028,true⟩) (.input ⟨1085,true⟩)) else (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) (.input ⟨288,false⟩)))) else
    (if v < 76621 then
    (if v < 76620 then (.xor (.input ⟨1239,true⟩) (.input ⟨1312,false⟩)) else (.conj (.xor (.input ⟨1028,true⟩) (.input ⟨1085,true⟩)) (.xor (.input ⟨1239,true⟩) (.input ⟨1312,false⟩)))) else
    (if v < 76622 then (.xor (.input ⟨1027,true⟩) (.input ⟨1244,true⟩)) else
    (if v < 76628 then (.xor (.neg (.xor (.input ⟨1027,true⟩) (.input ⟨1244,true⟩))) (.input ⟨105,true⟩)) else (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.input ⟨289,false⟩)))))) else
    (if v < 76634 then
    (if v < 76632 then
    (if v < 76630 then (.bank (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩))) (.neg (.xor (.input ⟨1027,true⟩) (.input ⟨89,true⟩))) (.input ⟨891,true⟩)) else (.xor (.input ⟨1029,true⟩) (.input ⟨1086,true⟩))) else
    (if v < 76633 then (.conj (.xor (.input ⟨1029,true⟩) (.input ⟨1086,true⟩)) (.xor (.input ⟨1344,true⟩) (.input ⟨1401,true⟩))) else (.xor (.input ⟨1027,true⟩) (.input ⟨1342,true⟩)))) else
    (if v < 76653 then
    (if v < 76647 then (.xor (.neg (.xor (.input ⟨1027,true⟩) (.input ⟨1342,true⟩))) (.input ⟨106,true⟩)) else (.xor (.input ⟨1030,true⟩) (.input ⟨1087,true⟩))) else
    (if v < 76696 then (.xor (.input ⟨1449,true⟩) (.input ⟨1522,false⟩)) else
    (if v < 76697 then (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨293,false⟩)) else (.bank (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.neg (.xor (.input ⟨1027,true⟩) (.input ⟨89,true⟩))) (.input ⟨895,true⟩))))))) else
    (if v < 76883 then
    (if v < 76702 then
    (if v < 76700 then
    (if v < 76699 then (.xor (.input ⟨1033,true⟩) (.input ⟨1090,true⟩)) else (.xor (.input ⟨1764,true⟩) (.input ⟨1821,true⟩))) else
    (if v < 76701 then (.conj (.xor (.input ⟨1033,true⟩) (.input ⟨1090,true⟩)) (.xor (.input ⟨1764,true⟩) (.input ⟨1821,true⟩))) else (.xor (.input ⟨1027,true⟩) (.input ⟨1762,true⟩)))) else
    (if v < 76704 then
    (if v < 76703 then (.xor (.neg (.xor (.input ⟨1027,true⟩) (.input ⟨1762,true⟩))) (.input ⟨110,true⟩)) else (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.neg (.input ⟨28,true⟩)) (.input ⟨293,false⟩))) else
    (if v < 76705 then (.conj (.xor (.input ⟨1033,true⟩) (.input ⟨1090,true⟩)) (.input ⟨1764,true⟩)) else
    (if v < 76880 then (.xor (.input ⟨1027,true⟩) (.input ⟨110,true⟩)) else (.bank (.xor (.input ⟨1301,true⟩) (.input ⟨91,true⟩)) (.neg (.xor (.input ⟨1132,true⟩) (.input ⟨90,true⟩))) (.input ⟨896,true⟩)))))) else
    (if v < 76902 then
    (if v < 76899 then
    (if v < 76898 then (.xor (.input ⟨1134,true⟩) (.input ⟨1191,true⟩)) else (.bank (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.xor (.input ⟨1447,true⟩) (.input ⟨25,true⟩)) (.input ⟨296,false⟩))) else
    (if v < 76900 then (.bank (.neg (.xor (.input ⟨1447,true⟩) (.input ⟨93,true⟩))) (.neg (.xor (.input ⟨1132,true⟩) (.input ⟨90,true⟩))) (.input ⟨898,true⟩)) else
    (if v < 76901 then (.xor (.input ⟨1135,true⟩) (.input ⟨1192,true⟩)) else (.xor (.input ⟨1450,true⟩) (.input ⟨1507,true⟩))))) else
    (if v < 76906 then
    (if v < 76904 then (.conj (.xor (.input ⟨1135,true⟩) (.input ⟨1192,true⟩)) (.xor (.input ⟨1450,true⟩) (.input ⟨1507,true⟩))) else (.xor (.neg (.xor (.input ⟨1132,true⟩) (.input ⟨1447,true⟩))) (.input ⟨113,true⟩))) else
    (if v < 76940 then (.xor (.input ⟨1450,true⟩) (.input ⟨1526,false⟩)) else
    (if v < 76951 then (.xor (.input ⟨1660,true⟩) (.input ⟨1736,false⟩)) else (.xor (.input ⟨1138,true⟩) (.input ⟨1195,true⟩)))))))

private def part15 (v : Nat) : E :=
  if v < 77227 then
    (if v < 77159 then
    (if v < 77130 then
    (if v < 77114 then
    (if v < 77108 then (.xor (.input ⟨1192,true⟩) (.input ⟨1211,false⟩)) else (.xor (.input ⟨1240,true⟩) (.input ⟨1297,true⟩))) else
    (if v < 77126 then (.xor (.input ⟨1451,true⟩) (.input ⟨1529,false⟩)) else (.xor (.input ⟨1556,true⟩) (.input ⟨1613,true⟩)))) else
    (if v < 77133 then
    (if v < 77132 then (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.xor (.input ⟨1559,true⟩) (.input ⟨26,true⟩)) (.input ⟨302,false⟩)) else (.conj (.xor (.input ⟨1241,true⟩) (.input ⟨1298,true⟩)) (.xor (.input ⟨1556,true⟩) (.input ⟨1634,false⟩)))) else
    (if v < 77134 then (.xor (.input ⟨1237,true⟩) (.input ⟨1559,true⟩)) else
    (if v < 77148 then (.xor (.neg (.xor (.input ⟨1237,true⟩) (.input ⟨1559,true⟩))) (.input ⟨119,true⟩)) else (.xor (.input ⟨1661,true⟩) (.input ⟨1739,false⟩)))))) else
    (if v < 77173 then
    (if v < 77165 then
    (if v < 77164 then (.xor (.input ⟨1243,true⟩) (.input ⟨1300,true⟩)) else (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.neg (.input ⟨28,true⟩)) (.input ⟨304,false⟩))) else
    (if v < 77166 then (.conj (.xor (.input ⟨1243,true⟩) (.input ⟨1300,true⟩)) (.input ⟨1766,true⟩)) else (.xor (.input ⟨1237,true⟩) (.input ⟨121,true⟩)))) else
    (if v < 77218 then
    (if v < 77216 then (.bank (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.neg (.xor (.input ⟨1244,true⟩) (.input ⟨122,false⟩))) (.input ⟨1929,true⟩)) else (.bank (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨304,false⟩))) else
    (if v < 77219 then (.conj (.xor (.input ⟨1243,true⟩) (.input ⟨1322,false⟩)) (.xor (.input ⟨1766,true⟩) (.input ⟨1823,true⟩))) else
    (if v < 77220 then (.xor (.input ⟨1244,true⟩) (.input ⟨1762,true⟩)) else (.xor (.neg (.xor (.input ⟨1244,true⟩) (.input ⟨1762,true⟩))) (.input ⟨121,true⟩))))))) else
    (if v < 77290 then
    (if v < 77266 then
    (if v < 77264 then
    (if v < 77263 then (.bank (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))) (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.input ⟨1929,true⟩)) else (.bank (.neg (.xor (.input ⟨1664,true⟩) (.input ⟨132,false⟩))) (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.input ⟨1932,true⟩))) else
    (if v < 77265 then (.conj (.xor (.input ⟨1299,true⟩) (.input ⟨1321,false⟩)) (.xor (.input ⟨1661,true⟩) (.input ⟨1739,false⟩))) else (.xor (.input ⟨1301,true⟩) (.input ⟨1664,true⟩)))) else
    (if v < 77287 then
    (if v < 77286 then (.xor (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨1664,true⟩))) (.input ⟨120,true⟩)) else (.bank (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.xor (.input ⟨1552,true⟩) (.input ⟨26,true⟩)) (.input ⟨306,false⟩))) else
    (if v < 77288 then (.bank (.neg (.xor (.input ⟨1552,true⟩) (.input ⟨94,true⟩))) (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩))) (.input ⟨908,true⟩)) else
    (if v < 77289 then (.xor (.input ⟨1346,true⟩) (.input ⟨1403,true⟩)) else (.xor (.input ⟨1557,true⟩) (.input ⟨1614,true⟩)))))) else
    (if v < 77297 then
    (if v < 77293 then
    (if v < 77292 then (.conj (.xor (.input ⟨1346,true⟩) (.input ⟨1403,true⟩)) (.xor (.input ⟨1557,true⟩) (.input ⟨1614,true⟩))) else (.xor (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨1552,true⟩))) (.input ⟨123,true⟩))) else
    (if v < 77294 then (.bank (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.xor (.input ⟨1559,true⟩) (.input ⟨26,true⟩)) (.input ⟨306,false⟩)) else
    (if v < 77295 then (.xor (.input ⟨1557,true⟩) (.input ⟨1636,false⟩)) else (.conj (.xor (.input ⟨1346,true⟩) (.input ⟨1403,true⟩)) (.xor (.input ⟨1557,true⟩) (.input ⟨1636,false⟩)))))) else
    (if v < 77376 then
    (if v < 77323 then (.xor (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨1559,true⟩))) (.input ⟨123,true⟩)) else (.xor (.input ⟨1767,true⟩) (.input ⟨1824,true⟩))) else
    (if v < 77438 then (.bank (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.input ⟨1933,true⟩)) else
    (if v < 77439 then (.bank (.xor (.input ⟨1447,true⟩) (.input ⟨25,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨311,false⟩)) else (.bank (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.neg (.xor (.input ⟨1447,true⟩) (.input ⟨93,true⟩))) (.input ⟨913,true⟩)))))))

private def part16 (v : Nat) : E :=
  if v < 77561 then
    (if v < 77480 then
    (if v < 77454 then
    (if v < 77442 then
    (if v < 77441 then (.xor (.input ⟨1453,true⟩) (.input ⟨1510,true⟩)) else (.xor (.input ⟨1768,true⟩) (.input ⟨1825,true⟩))) else
    (if v < 77444 then (.conj (.xor (.input ⟨1453,true⟩) (.input ⟨1510,true⟩)) (.xor (.input ⟨1768,true⟩) (.input ⟨1825,true⟩))) else (.xor (.neg (.xor (.input ⟨1447,true⟩) (.input ⟨1762,true⟩))) (.input ⟨128,true⟩)))) else
    (if v < 77471 then
    (if v < 77469 then (.bank (.neg (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩))) (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.input ⟨1936,true⟩)) else (.bank (.xor (.input ⟨1454,true⟩) (.input ⟨25,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨311,false⟩))) else
    (if v < 77472 then (.conj (.xor (.input ⟨1453,true⟩) (.input ⟨1532,false⟩)) (.xor (.input ⟨1768,true⟩) (.input ⟨1825,true⟩))) else
    (if v < 77473 then (.xor (.input ⟨1454,true⟩) (.input ⟨1762,true⟩)) else (.xor (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨1762,true⟩))) (.input ⟨128,true⟩)))))) else
    (if v < 77501 then
    (if v < 77498 then
    (if v < 77497 then (.bank (.neg (.xor (.input ⟨1559,true⟩) (.input ⟨131,false⟩))) (.neg (.xor (.input ⟨1511,true⟩) (.input ⟨129,false⟩))) (.input ⟨1936,true⟩)) else (.bank (.xor (.input ⟨1511,true⟩) (.input ⟨93,true⟩)) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨913,false⟩))) else
    (if v < 77499 then (.xor (.input ⟨1510,true⟩) (.input ⟨1532,false⟩)) else (.conj (.xor (.input ⟨1510,true⟩) (.input ⟨1532,false⟩)) (.xor (.input ⟨1768,true⟩) (.input ⟨1825,true⟩))))) else
    (if v < 77503 then
    (if v < 77502 then (.xor (.neg (.xor (.input ⟨1511,true⟩) (.input ⟨1762,true⟩))) (.input ⟨128,true⟩)) else (.conj (.xor (.input ⟨1510,true⟩) (.input ⟨1532,false⟩)) (.input ⟨1768,true⟩))) else
    (if v < 77514 then (.xor (.input ⟨1511,true⟩) (.input ⟨128,true⟩)) else
    (if v < 77560 then (.xor (.input ⟨1769,true⟩) (.input ⟨1826,true⟩)) else (.side true 0 1 2 0)))))) else
    (if v < 77584 then
    (if v < 77578 then
    (if v < 77575 then
    (if v < 77574 then (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.input ⟨32,false⟩) (.input ⟨826,false⟩)) else (.side true 0 1 2 4)) else
    (if v < 77577 then (.xor (.input ⟨187,true⟩) (.input ⟨1,true⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.neg (.input ⟨44,false⟩)) (.input ⟨827,false⟩)))) else
    (if v < 77580 then
    (if v < 77579 then (.conj (.xor (.input ⟨136,false⟩) (.input ⟨145,false⟩)) (.input ⟨409,false⟩)) else (.bank (.neg (.input ⟨54,false⟩)) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1849,true⟩))) else
    (if v < 77581 then (.conj (.xor (.input ⟨136,false⟩) (.input ⟨145,false⟩)) (.input ⟨419,false⟩)) else
    (if v < 77583 then (.xor (.input ⟨187,true⟩) (.input ⟨2,true⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.input ⟨56,false⟩) (.input ⟨828,false⟩)))))) else
    (if v < 77634 then
    (if v < 77586 then
    (if v < 77585 then (.conj (.xor (.input ⟨148,false⟩) (.input ⟨157,false⟩)) (.input ⟨514,true⟩)) else (.bank (.input ⟨66,false⟩) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1850,true⟩))) else
    (if v < 77633 then (.conj (.xor (.input ⟨148,false⟩) (.input ⟨157,false⟩)) (.input ⟨524,true⟩)) else (.side true 0 1 2 10))) else
    (if v < 77640 then
    (if v < 77635 then (.xor (.input ⟨187,true⟩) (.input ⟨7,true⟩)) else (.conj (.xor (.input ⟨180,true⟩) (.input ⟨202,false⟩)) (.input ⟨1113,false⟩))) else
    (if v < 77641 then (.xor (.input ⟨187,true⟩) (.input ⟨8,true⟩)) else
    (if v < 77685 then (.conj (.xor (.input ⟨181,true⟩) (.input ⟨208,false⟩)) (.input ⟨1218,true⟩)) else (.side true 0 1 2 14))))))

private def part17 (v : Nat) : E :=
  if v < 77727 then
    (if v < 77718 then
    (if v < 77701 then
    (if v < 77698 then
    (if v < 77693 then (.xor (.input ⟨187,true⟩) (.input ⟨12,true⟩)) else (.conj (.xor (.input ⟨185,true⟩) (.input ⟨222,false⟩)) (.input ⟨1638,true⟩))) else
    (if v < 77699 then (.side true 0 1 2 15) else (.xor (.input ⟨187,true⟩) (.input ⟨12,true⟩)))) else
    (if v < 77705 then
    (if v < 77702 then (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.neg (.input ⟨95,true⟩)) (.input ⟨837,false⟩)) else (.conj (.xor (.input ⟨185,true⟩) (.input ⟨222,false⟩)) (.input ⟨1644,false⟩))) else
    (if v < 77707 then (.xor (.input ⟨187,true⟩) (.input ⟨13,true⟩)) else
    (if v < 77708 then (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.input ⟨96,true⟩) (.input ⟨838,false⟩)) else (.conj (.xor (.input ⟨186,true⟩) (.input ⟨223,false⟩)) (.input ⟨1749,true⟩)))))) else
    (if v < 77722 then
    (if v < 77720 then
    (if v < 77719 then (.side true 0 0 1 4) else (.conj (.input ⟨136,false⟩) (.input ⟨406,false⟩))) else
    (if v < 77721 then (.bank (.neg (.input ⟨44,false⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨827,true⟩)) else (.conj (.input ⟨136,false⟩) (.input ⟨409,false⟩)))) else
    (if v < 77724 then
    (if v < 77723 then (.conj (.input ⟨136,false⟩) (.input ⟨419,false⟩)) else (.conj (.input ⟨148,false⟩) (.input ⟨511,true⟩))) else
    (if v < 77725 then (.bank (.input ⟨56,false⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨828,true⟩)) else
    (if v < 77726 then (.conj (.input ⟨148,false⟩) (.input ⟨514,true⟩)) else (.conj (.input ⟨148,false⟩) (.input ⟨524,true⟩))))))) else
    (if v < 77765 then
    (if v < 77734 then
    (if v < 77730 then
    (if v < 77729 then (.side true 0 0 1 5) else (.bank (.neg (.input ⟨56,false⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨828,true⟩))) else
    (if v < 77733 then (.conj (.input ⟨148,false⟩) (.input ⟨514,false⟩)) else (.bank (.input ⟨67,false⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨829,true⟩)))) else
    (if v < 77759 then
    (if v < 77758 then (.conj (.input ⟨159,false⟩) (.input ⟨619,true⟩)) else (.side true 0 0 1 10)) else
    (if v < 77763 then (.conj (.input ⟨180,true⟩) (.input ⟨1113,false⟩)) else
    (if v < 77764 then (.conj (.input ⟨181,true⟩) (.input ⟨1218,true⟩)) else (.bank (.input ⟨91,true⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨833,true⟩)))))) else
    (if v < 77772 then
    (if v < 77767 then
    (if v < 77766 then (.conj (.input ⟨181,true⟩) (.input ⟨1224,true⟩)) else (.conj (.input ⟨181,true⟩) (.input ⟨1231,true⟩))) else
    (if v < 77769 then (.side true 0 0 1 11) else
    (if v < 77770 then (.bank (.neg (.input ⟨91,true⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨833,true⟩)) else (.conj (.input ⟨181,true⟩) (.input ⟨1224,false⟩))))) else
    (if v < 77782 then
    (if v < 77776 then (.conj (.input ⟨182,true⟩) (.input ⟨1323,true⟩)) else (.side true 0 0 1 12)) else
    (if v < 77783 then (.bank (.input ⟨93,true⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨835,true⟩)) else
    (if v < 77794 then (.conj (.input ⟨183,true⟩) (.input ⟨1434,true⟩)) else (.side true 0 0 1 14))))))

private def part18 (v : Nat) : E :=
  if v < 78485 then
    (if v < 78346 then
    (if v < 77953 then
    (if v < 77797 then
    (if v < 77796 then (.conj (.input ⟨184,true⟩) (.input ⟨1533,false⟩)) else (.bank (.neg (.input ⟨94,true⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨836,true⟩))) else
    (if v < 77799 then (.conj (.input ⟨184,true⟩) (.input ⟨1539,false⟩)) else (.conj (.input ⟨185,true⟩) (.input ⟨1638,true⟩)))) else
    (if v < 77956 then
    (if v < 77954 then (.side true 2 0 1 8) else (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.neg (.input ⟨20,true⟩)) (.input ⟨228,false⟩))) else
    (if v < 77957 then (.xor (.input ⟨318,true⟩) (.input ⟨33,true⟩)) else
    (if v < 77958 then (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.input ⟨21,true⟩) (.input ⟨229,false⟩)) else (.conj (.xor (.input ⟨319,true⟩) (.input ⟨361,true⟩)) (.input ⟨1022,false⟩)))))) else
    (if v < 78371 then
    (if v < 78369 then
    (if v < 78347 then (.side true 3 0 1 4) else (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.input ⟨17,true⟩) (.input ⟨237,false⟩))) else
    (if v < 78370 then (.side true 3 0 1 8) else (.xor (.input ⟨422,true⟩) (.input ⟨45,true⟩)))) else
    (if v < 78376 then
    (if v < 78372 then (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.neg (.input ⟨20,true⟩)) (.input ⟨240,false⟩)) else (.conj (.xor (.input ⟨423,true⟩) (.input ⟨456,true⟩)) (.input ⟨917,true⟩))) else
    (if v < 78377 then (.xor (.input ⟨422,true⟩) (.input ⟨46,true⟩)) else
    (if v < 78378 then (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.input ⟨21,true⟩) (.input ⟨241,false⟩)) else (.conj (.xor (.input ⟨424,true⟩) (.input ⟨457,true⟩)) (.input ⟨1023,false⟩))))))) else
    (if v < 78784 then
    (if v < 78628 then
    (if v < 78488 then
    (if v < 78486 then (.side true 3 0 2 3) else (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.neg (.input ⟨15,true⟩)) (.input ⟨224,true⟩))) else
    (if v < 78489 then (.side true 3 0 2 4) else (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.input ⟨17,true⟩) (.input ⟨237,false⟩)))) else
    (if v < 78632 then
    (if v < 78631 then (.side true 3 1 2 3) else (.side true 3 1 2 4)) else
    (if v < 78633 then (.bank (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩)) (.input ⟨56,false⟩) (.input ⟨851,false⟩)) else
    (if v < 78782 then (.bank (.input ⟨66,false⟩) (.neg (.xor (.input ⟨465,true⟩) (.input ⟨54,false⟩))) (.input ⟨1873,true⟩)) else (.side true 4 0 1 4))))) else
    (if v < 78902 then
    (if v < 78899 then
    (if v < 78898 then (.bank (.neg (.input ⟨44,false⟩)) (.neg (.xor (.input ⟨527,true⟩) (.input ⟨56,false⟩))) (.input ⟨851,false⟩)) else (.side true 4 0 2 0)) else
    (if v < 78901 then (.xor (.input ⟨537,true⟩) (.input ⟨2,false⟩)) else (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) (.input ⟨1850,false⟩)))) else
    (if v < 78907 then
    (if v < 78903 then (.conj (.xor (.input ⟨511,false⟩) (.input ⟨524,false⟩)) (.input ⟨157,true⟩)) else (.xor (.input ⟨537,true⟩) (.input ⟨29,false⟩))) else
    (if v < 78908 then (.bank (.input ⟨41,false⟩) (.neg (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) (.input ⟨1862,false⟩)) else
    (if v < 78924 then (.conj (.xor (.input ⟨525,true⟩) (.input ⟨549,false⟩)) (.input ⟨339,true⟩)) else (.side true 4 0 2 4))))))

private def part19 (v : Nat) : E :=
  if v < 79240 then
    (if v < 79067 then
    (if v < 78956 then
    (if v < 78951 then
    (if v < 78927 then (.bank (.neg (.input ⟨54,false⟩)) (.neg (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) (.input ⟨1873,false⟩)) else (.side true 4 0 2 5)) else
    (if v < 78952 then (.side true 4 0 2 9) else (.xor (.input ⟨537,true⟩) (.input ⟨58,true⟩)))) else
    (if v < 78958 then
    (if v < 78957 then (.bank (.neg (.input ⟨111,false⟩)) (.neg (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) (.input ⟨1887,true⟩)) else (.conj (.xor (.input ⟨529,true⟩) (.input ⟨587,false⟩)) (.input ⟨1067,false⟩))) else
    (if v < 78962 then (.xor (.input ⟨537,true⟩) (.input ⟨59,true⟩)) else
    (if v < 78963 then (.bank (.input ⟨117,false⟩) (.neg (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) (.input ⟨1888,true⟩)) else (.conj (.xor (.input ⟨530,true⟩) (.input ⟨594,false⟩)) (.input ⟨1172,true⟩)))))) else
    (if v < 79071 then
    (if v < 79069 then
    (if v < 79068 then (.side true 4 1 2 4) else (.bank (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) (.neg (.input ⟨44,false⟩)) (.input ⟨851,true⟩))) else
    (if v < 79070 then (.bank (.neg (.input ⟨54,false⟩)) (.neg (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩))) (.input ⟨1873,false⟩)) else (.side true 4 1 2 5))) else
    (if v < 79221 then
    (if v < 79072 then (.bank (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) (.input ⟨67,false⟩) (.input ⟨862,false⟩)) else (.bank (.input ⟨77,false⟩) (.neg (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩))) (.input ⟨1884,true⟩))) else
    (if v < 79222 then (.side true 5 0 1 5) else
    (if v < 79239 then (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.neg (.input ⟨17,true⟩)) (.input ⟨249,true⟩)) else (.side true 5 0 1 9)))))) else
    (if v < 79278 then
    (if v < 79250 then
    (if v < 79246 then
    (if v < 79245 then (.xor (.input ⟨632,true⟩) (.input ⟨69,true⟩)) else (.conj (.xor (.input ⟨634,true⟩) (.input ⟨667,true⟩)) (.input ⟨1076,false⟩))) else
    (if v < 79249 then (.xor (.input ⟨632,true⟩) (.input ⟨70,true⟩)) else (.bank (.input ⟨90,true⟩) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨874,true⟩)))) else
    (if v < 79253 then
    (if v < 79252 then (.conj (.xor (.input ⟨635,true⟩) (.input ⟨668,true⟩)) (.input ⟨1174,true⟩)) else (.side true 5 0 1 10)) else
    (if v < 79254 then (.xor (.input ⟨632,true⟩) (.input ⟨70,true⟩)) else
    (if v < 79255 then (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.neg (.input ⟨22,true⟩)) (.input ⟨263,false⟩)) else (.conj (.xor (.input ⟨635,true⟩) (.input ⟨668,true⟩)) (.input ⟨1130,true⟩)))))) else
    (if v < 79288 then
    (if v < 79280 then
    (if v < 79279 then (.side true 5 0 1 12) else (.xor (.input ⟨632,true⟩) (.input ⟨72,true⟩))) else
    (if v < 79281 then (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨265,false⟩)) else
    (if v < 79285 then (.conj (.xor (.input ⟨637,true⟩) (.input ⟨670,true⟩)) (.input ⟨1340,true⟩)) else (.xor (.input ⟨632,true⟩) (.input ⟨73,true⟩))))) else
    (if v < 79304 then
    (if v < 79289 then (.bank (.input ⟨93,true⟩) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨877,true⟩)) else (.conj (.xor (.input ⟨638,true⟩) (.input ⟨671,true⟩)) (.input ⟨1489,true⟩))) else
    (if v < 79305 then (.side true 5 0 1 14) else
    (if v < 79308 then (.xor (.input ⟨632,true⟩) (.input ⟨74,true⟩)) else (.bank (.neg (.input ⟨94,true⟩)) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨878,true⟩)))))))

private def part20 (v : Nat) : E :=
  if v < 79437 then
    (if v < 79398 then
    (if v < 79388 then
    (if v < 79316 then
    (if v < 79311 then (.conj (.xor (.input ⟨639,true⟩) (.input ⟨672,true⟩)) (.input ⟨1594,false⟩)) else (.xor (.input ⟨632,true⟩) (.input ⟨75,true⟩))) else
    (if v < 79387 then (.conj (.xor (.input ⟨640,true⟩) (.input ⟨673,true⟩)) (.input ⟨1706,true⟩)) else (.side true 5 0 2 9))) else
    (if v < 79393 then
    (if v < 79392 then (.xor (.input ⟨642,true⟩) (.input ⟨69,true⟩)) else (.bank (.neg (.input ⟨111,false⟩)) (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.input ⟨1896,true⟩))) else
    (if v < 79394 then (.conj (.xor (.input ⟨634,true⟩) (.input ⟨692,false⟩)) (.input ⟨1076,false⟩)) else
    (if v < 79397 then (.xor (.input ⟨642,true⟩) (.input ⟨70,true⟩)) else (.conj (.xor (.input ⟨635,true⟩) (.input ⟨699,false⟩)) (.input ⟨1174,true⟩)))))) else
    (if v < 79428 then
    (if v < 79426 then
    (if v < 79399 then (.bank (.input ⟨117,false⟩) (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.input ⟨1897,true⟩)) else (.conj (.xor (.input ⟨635,true⟩) (.input ⟨699,false⟩)) (.input ⟨1181,true⟩))) else
    (if v < 79427 then (.side true 5 0 2 12) else (.xor (.input ⟨642,true⟩) (.input ⟨72,true⟩)))) else
    (if v < 79431 then
    (if v < 79429 then (.bank (.xor (.input ⟨642,true⟩) (.input ⟨18,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨265,false⟩)) else (.conj (.xor (.input ⟨637,true⟩) (.input ⟨710,false⟩)) (.input ⟨1340,true⟩))) else
    (if v < 79432 then (.bank (.neg (.input ⟨126,false⟩)) (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.input ⟨1899,true⟩)) else
    (if v < 79433 then (.conj (.xor (.input ⟨637,true⟩) (.input ⟨710,false⟩)) (.input ⟨1391,false⟩)) else (.xor (.input ⟨642,true⟩) (.input ⟨73,true⟩))))))) else
    (if v < 79519 then
    (if v < 79467 then
    (if v < 79465 then
    (if v < 79438 then (.bank (.input ⟨129,false⟩) (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.input ⟨1900,true⟩)) else (.conj (.xor (.input ⟨638,true⟩) (.input ⟨714,false⟩)) (.input ⟨1496,true⟩))) else
    (if v < 79466 then (.side true 5 0 2 15) else (.xor (.input ⟨642,true⟩) (.input ⟨75,true⟩)))) else
    (if v < 79472 then
    (if v < 79468 then (.bank (.xor (.input ⟨642,true⟩) (.input ⟨18,true⟩)) (.neg (.input ⟨27,true⟩)) (.input ⟨268,false⟩)) else (.conj (.xor (.input ⟨640,true⟩) (.input ⟨719,false⟩)) (.input ⟨1655,true⟩))) else
    (if v < 79473 then (.xor (.input ⟨642,true⟩) (.input ⟨76,true⟩)) else
    (if v < 79474 then (.bank (.xor (.input ⟨642,true⟩) (.input ⟨18,true⟩)) (.input ⟨28,true⟩) (.input ⟨269,false⟩)) else (.conj (.xor (.input ⟨641,true⟩) (.input ⟨720,false⟩)) (.input ⟨1760,false⟩)))))) else
    (if v < 79626 then
    (if v < 79623 then
    (if v < 79520 then (.side true 5 1 2 6) else (.bank (.input ⟨87,false⟩) (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.input ⟨1894,true⟩))) else
    (if v < 79624 then (.side true 6 0 2 0) else (.xor (.input ⟨747,true⟩) (.input ⟨4,false⟩)))) else
    (if v < 79634 then
    (if v < 79627 then (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1852,false⟩)) else (.conj (.xor (.input ⟨721,false⟩) (.input ⟨734,false⟩)) (.input ⟨178,true⟩))) else
    (if v < 79638 then (.xor (.input ⟨747,true⟩) (.input ⟨78,true⟩)) else
    (if v < 79639 then (.bank (.input ⟨104,false⟩) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1903,true⟩)) else (.conj (.xor (.input ⟨738,true⟩) (.input ⟨789,false⟩)) (.input ⟨971,true⟩)))))))

private def part21 (v : Nat) : E :=
  if v < 79737 then
    (if v < 79727 then
    (if v < 79722 then
    (if v < 79719 then
    (if v < 79718 then (.side true 6 0 2 11) else (.xor (.input ⟨747,true⟩) (.input ⟨81,true⟩))) else
    (if v < 79720 then (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.neg (.input ⟨23,true⟩)) (.input ⟨273,false⟩)) else (.conj (.xor (.input ⟨741,true⟩) (.input ⟨810,false⟩)) (.input ⟨1236,true⟩)))) else
    (if v < 79724 then
    (if v < 79723 then (.bank (.neg (.input ⟨122,false⟩)) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1906,true⟩)) else (.conj (.xor (.input ⟨741,true⟩) (.input ⟨810,false⟩)) (.input ⟨1294,false⟩))) else
    (if v < 79725 then (.xor (.input ⟨747,true⟩) (.input ⟨82,true⟩)) else
    (if v < 79726 then (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.input ⟨24,true⟩) (.input ⟨274,false⟩)) else (.conj (.xor (.input ⟨742,true⟩) (.input ⟨815,false⟩)) (.input ⟨1341,false⟩)))))) else
    (if v < 79731 then
    (if v < 79729 then
    (if v < 79728 then (.conj (.xor (.input ⟨742,true⟩) (.input ⟨815,false⟩)) (.input ⟨1392,true⟩)) else (.bank (.input ⟨126,false⟩) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1907,true⟩))) else
    (if v < 79730 then (.conj (.xor (.input ⟨742,true⟩) (.input ⟨815,false⟩)) (.input ⟨1399,true⟩)) else (.side true 6 0 2 12))) else
    (if v < 79733 then
    (if v < 79732 then (.xor (.input ⟨747,true⟩) (.input ⟨82,true⟩)) else (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨274,false⟩))) else
    (if v < 79735 then (.conj (.xor (.input ⟨742,true⟩) (.input ⟨815,false⟩)) (.input ⟨1341,true⟩)) else
    (if v < 79736 then (.bank (.neg (.input ⟨126,false⟩)) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1907,true⟩)) else (.conj (.xor (.input ⟨742,true⟩) (.input ⟨815,false⟩)) (.input ⟨1399,false⟩))))))) else
    (if v < 79780 then
    (if v < 79757 then
    (if v < 79742 then
    (if v < 79741 then (.xor (.input ⟨747,true⟩) (.input ⟨83,true⟩)) else (.bank (.input ⟨129,false⟩) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1908,true⟩))) else
    (if v < 79756 then (.conj (.xor (.input ⟨743,true⟩) (.input ⟨819,false⟩)) (.input ⟨1504,true⟩)) else (.side true 6 0 2 14))) else
    (if v < 79763 then
    (if v < 79760 then (.xor (.input ⟨747,true⟩) (.input ⟨84,true⟩)) else (.conj (.xor (.input ⟨744,true⟩) (.input ⟨822,false⟩)) (.input ⟨1602,false⟩))) else
    (if v < 79767 then (.xor (.input ⟨747,true⟩) (.input ⟨85,true⟩)) else
    (if v < 79768 then (.bank (.input ⟨132,false⟩) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1910,true⟩)) else (.conj (.xor (.input ⟨745,true⟩) (.input ⟨824,false⟩)) (.input ⟨1714,true⟩)))))) else
    (if v < 79793 then
    (if v < 79790 then
    (if v < 79782 then (.side true 6 0 1 0) else (.conj (.input ⟨721,false⟩) (.input ⟨178,true⟩))) else
    (if v < 79791 then (.conj (.input ⟨738,true⟩) (.input ⟨971,true⟩)) else
    (if v < 79792 then (.side true 6 0 1 3) else (.bank (.neg (.input ⟨19,true⟩)) (.neg (.input ⟨15,true⟩)) (.input ⟨227,true⟩))))) else
    (if v < 79821 then
    (if v < 79817 then (.conj (.input ⟨735,true⟩) (.input ⟨317,true⟩)) else (.side true 6 0 1 8)) else
    (if v < 79826 then (.conj (.input ⟨738,true⟩) (.input ⟨971,false⟩)) else
    (if v < 79830 then (.side true 6 0 1 9) else (.conj (.input ⟨739,true⟩) (.input ⟨1084,false⟩)))))))

private def part22 (v : Nat) : E :=
  if v < 79879 then
    (if v < 79851 then
    (if v < 79844 then
    (if v < 79840 then
    (if v < 79835 then (.conj (.input ⟨740,true⟩) (.input ⟨1189,true⟩)) else (.side true 6 0 1 10)) else
    (if v < 79841 then (.bank (.neg (.input ⟨19,true⟩)) (.input ⟨23,true⟩) (.input ⟨273,false⟩)) else (.conj (.input ⟨741,true⟩) (.input ⟨1236,false⟩)))) else
    (if v < 79848 then
    (if v < 79847 then (.side true 6 0 1 11) else (.conj (.input ⟨741,true⟩) (.input ⟨1287,false⟩))) else
    (if v < 79849 then (.conj (.input ⟨741,true⟩) (.input ⟨1294,false⟩)) else
    (if v < 79850 then (.bank (.neg (.input ⟨19,true⟩)) (.input ⟨24,true⟩) (.input ⟨274,false⟩)) else (.conj (.input ⟨742,true⟩) (.input ⟨1341,false⟩)))))) else
    (if v < 79860 then
    (if v < 79854 then
    (if v < 79853 then (.conj (.input ⟨742,true⟩) (.input ⟨1392,true⟩)) else (.side true 6 0 1 12)) else
    (if v < 79855 then (.bank (.neg (.input ⟨19,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨274,false⟩)) else (.conj (.input ⟨742,true⟩) (.input ⟨1341,true⟩)))) else
    (if v < 79871 then
    (if v < 79861 then (.conj (.input ⟨743,true⟩) (.input ⟨1497,true⟩)) else (.conj (.input ⟨743,true⟩) (.input ⟨1504,true⟩))) else
    (if v < 79874 then (.side true 6 0 1 14) else
    (if v < 79878 then (.conj (.input ⟨744,true⟩) (.input ⟨1602,false⟩)) else (.conj (.input ⟨745,true⟩) (.input ⟨1707,true⟩))))))) else
    (if v < 80060 then
    (if v < 80014 then
    (if v < 80010 then
    (if v < 80009 then (.conj (.input ⟨745,true⟩) (.input ⟨1714,true⟩)) else (.side true 8 0 1 4)) else
    (if v < 80013 then (.xor (.input ⟨921,true⟩) (.input ⟨45,false⟩)) else (.bank (.neg (.input ⟨44,false⟩)) (.neg (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩))) (.input ⟨853,false⟩)))) else
    (if v < 80048 then
    (if v < 80046 then (.conj (.xor (.input ⟨917,true⟩) (.input ⟨933,false⟩)) (.input ⟨456,true⟩)) else (.side true 8 0 1 8)) else
    (if v < 80058 then (.bank (.input ⟨89,true⟩) (.neg (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩))) (.input ⟨881,true⟩)) else
    (if v < 80059 then (.side true 8 0 1 10) else (.xor (.input ⟨921,true⟩) (.input ⟨97,true⟩)))))) else
    (if v < 80084 then
    (if v < 80065 then
    (if v < 80061 then (.bank (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.neg (.input ⟨22,true⟩)) (.input ⟨280,false⟩)) else (.conj (.xor (.input ⟨922,true⟩) (.input ⟨972,true⟩)) (.input ⟨1133,true⟩))) else
    (if v < 80070 then (.xor (.input ⟨921,true⟩) (.input ⟨98,true⟩)) else (.conj (.xor (.input ⟨923,true⟩) (.input ⟨973,true⟩)) (.input ⟨1307,true⟩)))) else
    (if v < 80086 then
    (if v < 80085 then (.side true 8 0 1 12) else (.xor (.input ⟨921,true⟩) (.input ⟨99,true⟩))) else
    (if v < 80087 then (.bank (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨282,false⟩)) else
    (if v < 80091 then (.conj (.xor (.input ⟨924,true⟩) (.input ⟨974,true⟩)) (.input ⟨1343,true⟩)) else (.xor (.input ⟨921,true⟩) (.input ⟨100,true⟩)))))))

private def part23 (v : Nat) : E :=
  if v < 80480 then
    (if v < 80448 then
    (if v < 80440 then
    (if v < 80136 then
    (if v < 80135 then (.conj (.xor (.input ⟨925,true⟩) (.input ⟨975,true⟩)) (.input ⟨1517,true⟩)) else (.side true 8 0 2 0)) else
    (if v < 80439 then (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨929,true⟩) (.input ⟨104,false⟩))) (.input ⟨1853,false⟩)) else (.side true 9 0 1 4))) else
    (if v < 80444 then
    (if v < 80443 then (.xor (.input ⟨1027,true⟩) (.input ⟨46,false⟩)) else (.bank (.neg (.input ⟨44,false⟩)) (.neg (.xor (.input ⟨1027,true⟩) (.input ⟨89,true⟩))) (.input ⟨854,false⟩))) else
    (if v < 80446 then (.conj (.xor (.input ⟨1023,true⟩) (.input ⟨1050,false⟩)) (.input ⟨457,true⟩)) else
    (if v < 80447 then (.xor (.input ⟨1027,true⟩) (.input ⟨58,false⟩)) else (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.input ⟨17,true⟩) (.input ⟨252,true⟩)))))) else
    (if v < 80457 then
    (if v < 80453 then
    (if v < 80452 then (.conj (.xor (.input ⟨1024,true⟩) (.input ⟨1060,false⟩)) (.input ⟨529,false⟩)) else (.side true 9 0 1 5)) else
    (if v < 80456 then (.xor (.input ⟨1027,true⟩) (.input ⟨58,false⟩)) else (.bank (.neg (.input ⟨56,false⟩)) (.neg (.xor (.input ⟨1027,true⟩) (.input ⟨89,true⟩))) (.input ⟨864,false⟩)))) else
    (if v < 80462 then
    (if v < 80459 then (.conj (.xor (.input ⟨1024,true⟩) (.input ⟨1060,false⟩)) (.input ⟨562,true⟩)) else (.xor (.input ⟨1027,true⟩) (.input ⟨69,false⟩))) else
    (if v < 80463 then (.bank (.input ⟨67,false⟩) (.neg (.xor (.input ⟨1027,true⟩) (.input ⟨89,true⟩))) (.input ⟨873,false⟩)) else
    (if v < 80479 then (.conj (.xor (.input ⟨1025,true⟩) (.input ⟨1069,false⟩)) (.input ⟨667,false⟩)) else (.side true 9 0 1 9)))))) else
    (if v < 80511 then
    (if v < 80490 then
    (if v < 80483 then
    (if v < 80482 then (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.input ⟨22,true⟩) (.input ⟨287,false⟩)) else (.side true 9 0 1 10)) else
    (if v < 80485 then (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.neg (.input ⟨22,true⟩)) (.input ⟨287,false⟩)) else (.xor (.input ⟨1027,true⟩) (.input ⟨105,true⟩)))) else
    (if v < 80505 then
    (if v < 80504 then (.conj (.xor (.input ⟨1028,true⟩) (.input ⟨1085,true⟩)) (.input ⟨1312,true⟩)) else (.side true 9 0 1 12)) else
    (if v < 80506 then (.xor (.input ⟨1027,true⟩) (.input ⟨106,true⟩)) else
    (if v < 80507 then (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨289,false⟩)) else (.conj (.xor (.input ⟨1029,true⟩) (.input ⟨1086,true⟩)) (.input ⟨1344,true⟩)))))) else
    (if v < 80874 then
    (if v < 80869 then
    (if v < 80516 then (.xor (.input ⟨1027,true⟩) (.input ⟨107,true⟩)) else (.conj (.xor (.input ⟨1030,true⟩) (.input ⟨1087,true⟩)) (.input ⟨1522,true⟩))) else
    (if v < 80870 then (.side true 10 0 1 4) else
    (if v < 80873 then (.xor (.input ⟨1132,true⟩) (.input ⟨47,false⟩)) else (.bank (.neg (.input ⟨44,false⟩)) (.neg (.xor (.input ⟨1132,true⟩) (.input ⟨90,true⟩))) (.input ⟨855,false⟩))))) else
    (if v < 80877 then
    (if v < 80876 then (.conj (.xor (.input ⟨1128,true⟩) (.input ⟨1155,false⟩)) (.input ⟨458,true⟩)) else (.xor (.input ⟨1132,true⟩) (.input ⟨59,false⟩))) else
    (if v < 80878 then (.bank (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.input ⟨17,true⟩) (.input ⟨253,true⟩)) else
    (if v < 80882 then (.conj (.xor (.input ⟨1129,true⟩) (.input ⟨1165,false⟩)) (.input ⟨530,false⟩)) else (.side true 10 0 1 5))))))

private def part24 (v : Nat) : E :=
  if v < 80976 then
    (if v < 80931 then
    (if v < 80892 then
    (if v < 80887 then
    (if v < 80886 then (.xor (.input ⟨1132,true⟩) (.input ⟨59,false⟩)) else (.bank (.neg (.input ⟨56,false⟩)) (.neg (.xor (.input ⟨1132,true⟩) (.input ⟨90,true⟩))) (.input ⟨865,false⟩))) else
    (if v < 80889 then (.conj (.xor (.input ⟨1129,true⟩) (.input ⟨1165,false⟩)) (.input ⟨563,true⟩)) else (.xor (.input ⟨1132,true⟩) (.input ⟨70,false⟩)))) else
    (if v < 80918 then
    (if v < 80893 then (.bank (.input ⟨67,false⟩) (.neg (.xor (.input ⟨1132,true⟩) (.input ⟨90,true⟩))) (.input ⟨874,false⟩)) else (.conj (.xor (.input ⟨1130,true⟩) (.input ⟨1174,false⟩)) (.input ⟨668,false⟩))) else
    (if v < 80920 then (.side true 10 0 1 10) else
    (if v < 80930 then (.bank (.input ⟨91,true⟩) (.neg (.xor (.input ⟨1132,true⟩) (.input ⟨90,true⟩))) (.input ⟨896,true⟩)) else (.side true 10 0 1 12))))) else
    (if v < 80942 then
    (if v < 80933 then
    (if v < 80932 then (.xor (.input ⟨1132,true⟩) (.input ⟨112,true⟩)) else (.bank (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨295,false⟩))) else
    (if v < 80937 then (.conj (.xor (.input ⟨1134,true⟩) (.input ⟨1191,true⟩)) (.input ⟨1345,true⟩)) else (.xor (.input ⟨1132,true⟩) (.input ⟨113,true⟩)))) else
    (if v < 80970 then
    (if v < 80969 then (.conj (.xor (.input ⟨1135,true⟩) (.input ⟨1192,true⟩)) (.input ⟨1526,true⟩)) else (.side true 10 0 1 15)) else
    (if v < 80971 then (.xor (.input ⟨1132,true⟩) (.input ⟨115,true⟩)) else
    (if v < 80972 then (.bank (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.neg (.input ⟨27,true⟩)) (.input ⟨298,false⟩)) else (.conj (.xor (.input ⟨1137,true⟩) (.input ⟨1194,true⟩)) (.input ⟨1660,true⟩))))))) else
    (if v < 81217 then
    (if v < 81060 then
    (if v < 80978 then
    (if v < 80977 then (.xor (.input ⟨1132,true⟩) (.input ⟨116,true⟩)) else (.bank (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.input ⟨28,true⟩) (.input ⟨299,false⟩))) else
    (if v < 81058 then (.conj (.xor (.input ⟨1138,true⟩) (.input ⟨1195,true⟩)) (.input ⟨1765,false⟩)) else (.side true 10 0 2 9))) else
    (if v < 81205 then
    (if v < 81203 then (.bank (.neg (.input ⟨111,false⟩)) (.neg (.xor (.input ⟨1139,true⟩) (.input ⟨117,false⟩))) (.input ⟨1918,false⟩)) else (.side true 10 1 2 10)) else
    (if v < 81215 then (.bank (.input ⟨122,false⟩) (.neg (.xor (.input ⟨1196,true⟩) (.input ⟨117,false⟩))) (.input ⟨1924,true⟩)) else
    (if v < 81216 then (.side true 10 1 2 12) else (.xor (.input ⟨1196,true⟩) (.input ⟨112,true⟩)))))) else
    (if v < 81295 then
    (if v < 81226 then
    (if v < 81222 then (.conj (.xor (.input ⟨1191,true⟩) (.input ⟨1207,false⟩)) (.input ⟨1345,true⟩)) else (.xor (.input ⟨1196,true⟩) (.input ⟨113,true⟩))) else
    (if v < 81227 then (.bank (.input ⟨129,false⟩) (.neg (.xor (.input ⟨1196,true⟩) (.input ⟨117,false⟩))) (.input ⟨1926,true⟩)) else (.conj (.xor (.input ⟨1192,true⟩) (.input ⟨1211,false⟩)) (.input ⟨1526,true⟩)))) else
    (if v < 81299 then
    (if v < 81296 then (.side true 11 0 1 4) else (.xor (.input ⟨1237,true⟩) (.input ⟨48,false⟩))) else
    (if v < 81300 then (.bank (.neg (.input ⟨44,false⟩)) (.neg (.xor (.input ⟨1237,true⟩) (.input ⟨91,true⟩))) (.input ⟨856,false⟩)) else
    (if v < 81302 then (.conj (.xor (.input ⟨1233,true⟩) (.input ⟨1260,false⟩)) (.input ⟨459,true⟩)) else (.xor (.input ⟨1237,true⟩) (.input ⟨60,false⟩)))))))

private def part25 (v : Nat) : E :=
  if v < 81433 then
    (if v < 81357 then
    (if v < 81312 then
    (if v < 81308 then
    (if v < 81304 then (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.input ⟨17,true⟩) (.input ⟨254,true⟩)) else (.conj (.xor (.input ⟨1234,true⟩) (.input ⟨1270,false⟩)) (.input ⟨531,false⟩))) else
    (if v < 81309 then (.side true 11 0 1 5) else (.xor (.input ⟨1237,true⟩) (.input ⟨60,false⟩)))) else
    (if v < 81315 then
    (if v < 81313 then (.bank (.neg (.input ⟨56,false⟩)) (.neg (.xor (.input ⟨1237,true⟩) (.input ⟨91,true⟩))) (.input ⟨866,false⟩)) else (.conj (.xor (.input ⟨1234,true⟩) (.input ⟨1270,false⟩)) (.input ⟨564,true⟩))) else
    (if v < 81318 then (.xor (.input ⟨1237,true⟩) (.input ⟨71,false⟩)) else
    (if v < 81319 then (.bank (.input ⟨67,false⟩) (.neg (.xor (.input ⟨1237,true⟩) (.input ⟨91,true⟩))) (.input ⟨875,false⟩)) else (.conj (.xor (.input ⟨1235,true⟩) (.input ⟨1279,false⟩)) (.input ⟨669,false⟩)))))) else
    (if v < 81363 then
    (if v < 81360 then
    (if v < 81358 then (.side true 11 0 1 11) else (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.input ⟨24,true⟩) (.input ⟨300,false⟩))) else
    (if v < 81361 then (.side true 11 0 1 12) else (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨300,false⟩)))) else
    (if v < 81424 then
    (if v < 81368 then (.xor (.input ⟨1237,true⟩) (.input ⟨118,true⟩)) else (.conj (.xor (.input ⟨1240,true⟩) (.input ⟨1297,true⟩)) (.input ⟨1529,true⟩))) else
    (if v < 81431 then (.side true 11 0 2 3) else
    (if v < 81432 then (.xor (.input ⟨1244,true⟩) (.input ⟨48,false⟩)) else (.bank (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) (.input ⟨16,true⟩) (.input ⟨243,true⟩))))))) else
    (if v < 81497 then
    (if v < 81488 then
    (if v < 81438 then
    (if v < 81437 then (.conj (.xor (.input ⟨1233,true⟩) (.input ⟨1267,false⟩)) (.input ⟨426,false⟩)) else (.side true 11 0 2 4)) else
    (if v < 81441 then (.xor (.input ⟨1244,true⟩) (.input ⟨48,false⟩)) else (.conj (.xor (.input ⟨1233,true⟩) (.input ⟨1267,false⟩)) (.input ⟨459,true⟩)))) else
    (if v < 81493 then
    (if v < 81489 then (.side true 11 0 2 9) else (.xor (.input ⟨1244,true⟩) (.input ⟨105,false⟩))) else
    (if v < 81494 then (.bank (.neg (.input ⟨111,false⟩)) (.neg (.xor (.input ⟨1244,true⟩) (.input ⟨122,false⟩))) (.input ⟨1919,false⟩)) else
    (if v < 81496 then (.conj (.xor (.input ⟨1239,true⟩) (.input ⟨1312,false⟩)) (.input ⟨1097,false⟩)) else (.bank (.input ⟨117,false⟩) (.neg (.xor (.input ⟨1244,true⟩) (.input ⟨122,false⟩))) (.input ⟨1924,false⟩)))))) else
    (if v < 81581 then
    (if v < 81500 then
    (if v < 81498 then (.side true 11 0 2 10) else (.bank (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) (.neg (.input ⟨22,true⟩)) (.input ⟨294,true⟩))) else
    (if v < 81502 then (.side true 11 0 2 11) else
    (if v < 81580 then (.bank (.input ⟨126,false⟩) (.neg (.xor (.input ⟨1244,true⟩) (.input ⟨122,false⟩))) (.input ⟨1929,true⟩)) else (.side true 11 1 2 4)))) else
    (if v < 81584 then
    (if v < 81583 then (.xor (.input ⟨1301,true⟩) (.input ⟨48,false⟩)) else (.bank (.xor (.input ⟨1301,true⟩) (.input ⟨91,true⟩)) (.neg (.input ⟨44,false⟩)) (.input ⟨856,true⟩))) else
    (if v < 81587 then (.conj (.xor (.input ⟨1260,false⟩) (.input ⟨1267,false⟩)) (.input ⟨459,true⟩)) else
    (if v < 81588 then (.xor (.input ⟨1301,true⟩) (.input ⟨60,false⟩)) else (.conj (.xor (.input ⟨1270,false⟩) (.input ⟨1277,false⟩)) (.input ⟨531,false⟩)))))))

private def part26 (v : Nat) : E :=
  if v < 81890 then
    (if v < 81795 then
    (if v < 81613 then
    (if v < 81611 then
    (if v < 81607 then (.side true 11 1 2 6) else (.xor (.input ⟨1301,true⟩) (.input ⟨71,false⟩))) else
    (if v < 81612 then (.bank (.neg (.input ⟨77,false⟩)) (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.input ⟨1898,false⟩)) else (.conj (.xor (.input ⟨1279,false⟩) (.input ⟨1286,false⟩)) (.input ⟨705,false⟩)))) else
    (if v < 81616 then
    (if v < 81615 then (.xor (.input ⟨1301,true⟩) (.input ⟨81,false⟩)) else (.bank (.input ⟨87,false⟩) (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.input ⟨1906,false⟩))) else
    (if v < 81642 then (.conj (.xor (.input ⟨1287,false⟩) (.input ⟨1294,false⟩)) (.input ⟨810,true⟩)) else
    (if v < 81793 then (.side true 11 1 2 11) else (.side true 12 0 1 11))))) else
    (if v < 81799 then
    (if v < 81797 then
    (if v < 81796 then (.bank (.neg (.input ⟨91,true⟩)) (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩))) (.input ⟨902,false⟩)) else (.side true 12 0 1 12)) else
    (if v < 81798 then (.bank (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.input ⟨25,true⟩) (.input ⟨305,false⟩)) else (.bank (.input ⟨93,true⟩) (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩))) (.input ⟨907,true⟩)))) else
    (if v < 81802 then
    (if v < 81800 then (.side true 12 0 1 13) else (.bank (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.neg (.input ⟨25,true⟩)) (.input ⟨305,false⟩))) else
    (if v < 81807 then (.xor (.input ⟨1342,true⟩) (.input ⟨123,true⟩)) else
    (if v < 81889 then (.conj (.xor (.input ⟨1346,true⟩) (.input ⟨1403,true⟩)) (.input ⟨1636,true⟩)) else (.side true 12 0 2 6)))))) else
    (if v < 81939 then
    (if v < 81899 then
    (if v < 81895 then
    (if v < 81894 then (.xor (.input ⟨1349,true⟩) (.input ⟨72,false⟩)) else (.bank (.neg (.input ⟨77,false⟩)) (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))) (.input ⟨1899,false⟩))) else
    (if v < 81896 then (.conj (.xor (.input ⟨1340,true⟩) (.input ⟨1391,false⟩)) (.input ⟨710,false⟩)) else (.xor (.input ⟨1349,true⟩) (.input ⟨82,false⟩)))) else
    (if v < 81936 then
    (if v < 81900 then (.bank (.input ⟨87,false⟩) (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))) (.input ⟨1907,false⟩)) else (.conj (.xor (.input ⟨1341,true⟩) (.input ⟨1399,false⟩)) (.input ⟨815,true⟩))) else
    (if v < 81937 then (.side true 12 0 2 11) else
    (if v < 81938 then (.bank (.xor (.input ⟨1349,true⟩) (.input ⟨24,true⟩)) (.neg (.input ⟨23,true⟩)) (.input ⟨300,true⟩)) else (.bank (.neg (.input ⟨122,false⟩)) (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))) (.input ⟨1929,false⟩)))))) else
    (if v < 82028 then
    (if v < 82019 then
    (if v < 81941 then (.side true 12 0 2 12) else (.bank (.input ⟨129,false⟩) (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))) (.input ⟨1933,true⟩))) else
    (if v < 82026 then (.side true 12 1 2 5) else (.xor (.input ⟨1406,true⟩) (.input ⟨72,false⟩)))) else
    (if v < 82032 then
    (if v < 82029 then (.bank (.xor (.input ⟨1406,true⟩) (.input ⟨92,true⟩)) (.input ⟨67,false⟩) (.input ⟨876,true⟩)) else (.conj (.xor (.input ⟨1384,false⟩) (.input ⟨1391,false⟩)) (.input ⟨670,false⟩))) else
    (if v < 82033 then (.side true 12 1 2 6) else
    (if v < 82037 then (.xor (.input ⟨1406,true⟩) (.input ⟨72,false⟩)) else (.bank (.neg (.input ⟨77,false⟩)) (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.input ⟨1899,false⟩)))))))

private def part27 (v : Nat) : E :=
  if v < 82237 then
    (if v < 82164 then
    (if v < 82078 then
    (if v < 82041 then
    (if v < 82039 then (.conj (.xor (.input ⟨1384,false⟩) (.input ⟨1391,false⟩)) (.input ⟨710,false⟩)) else (.xor (.input ⟨1406,true⟩) (.input ⟨82,false⟩))) else
    (if v < 82042 then (.bank (.input ⟨87,false⟩) (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.input ⟨1907,false⟩)) else (.conj (.xor (.input ⟨1392,false⟩) (.input ⟨1399,false⟩)) (.input ⟨815,true⟩)))) else
    (if v < 82082 then
    (if v < 82081 then (.side true 12 1 2 11) else (.side true 12 1 2 12)) else
    (if v < 82160 then (.bank (.xor (.input ⟨1406,true⟩) (.input ⟨92,true⟩)) (.input ⟨93,true⟩) (.input ⟨907,false⟩)) else
    (if v < 82161 then (.side true 13 0 1 5) else (.xor (.input ⟨1447,true⟩) (.input ⟨62,false⟩)))))) else
    (if v < 82171 then
    (if v < 82167 then
    (if v < 82165 then (.bank (.neg (.input ⟨56,false⟩)) (.neg (.xor (.input ⟨1447,true⟩) (.input ⟨93,true⟩))) (.input ⟨868,false⟩)) else (.conj (.xor (.input ⟨1444,true⟩) (.input ⟨1480,false⟩)) (.input ⟨566,true⟩))) else
    (if v < 82170 then (.xor (.input ⟨1447,true⟩) (.input ⟨73,false⟩)) else (.bank (.input ⟨67,false⟩) (.neg (.xor (.input ⟨1447,true⟩) (.input ⟨93,true⟩))) (.input ⟨877,false⟩)))) else
    (if v < 82233 then
    (if v < 82232 then (.conj (.xor (.input ⟨1445,true⟩) (.input ⟨1489,false⟩)) (.input ⟨671,false⟩)) else (.side true 13 0 1 12)) else
    (if v < 82235 then (.bank (.xor (.input ⟨1447,true⟩) (.input ⟨25,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨305,true⟩)) else
    (if v < 82236 then (.side true 13 0 1 13) else (.bank (.xor (.input ⟨1447,true⟩) (.input ⟨25,true⟩)) (.input ⟨26,true⟩) (.input ⟨309,false⟩))))))) else
    (if v < 82316 then
    (if v < 82263 then
    (if v < 82260 then
    (if v < 82259 then (.bank (.input ⟨94,true⟩) (.neg (.xor (.input ⟨1447,true⟩) (.input ⟨93,true⟩))) (.input ⟨911,true⟩)) else (.side true 13 0 2 0)) else
    (if v < 82262 then (.xor (.input ⟨1454,true⟩) (.input ⟨10,false⟩)) else (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.input ⟨1858,false⟩)))) else
    (if v < 82274 then
    (if v < 82270 then (.conj (.xor (.input ⟨1428,false⟩) (.input ⟨1441,false⟩)) (.input ⟨217,true⟩)) else (.xor (.input ⟨1454,true⟩) (.input ⟨100,false⟩))) else
    (if v < 82275 then (.bank (.input ⟨104,false⟩) (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.input ⟨1915,false⟩)) else
    (if v < 82315 then (.conj (.xor (.input ⟨1448,true⟩) (.input ⟨1517,false⟩)) (.input ⟨1001,true⟩)) else (.side true 13 0 2 6))))) else
    (if v < 82326 then
    (if v < 82321 then
    (if v < 82320 then (.xor (.input ⟨1454,true⟩) (.input ⟨73,false⟩)) else (.bank (.neg (.input ⟨77,false⟩)) (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.input ⟨1900,false⟩))) else
    (if v < 82322 then (.conj (.xor (.input ⟨1445,true⟩) (.input ⟨1496,false⟩)) (.input ⟨714,false⟩)) else
    (if v < 82325 then (.xor (.input ⟨1454,true⟩) (.input ⟨83,false⟩)) else (.bank (.input ⟨87,false⟩) (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.input ⟨1908,false⟩))))) else
    (if v < 82341 then
    (if v < 82340 then (.conj (.xor (.input ⟨1446,true⟩) (.input ⟨1504,false⟩)) (.input ⟨819,true⟩)) else (.side true 13 0 2 9)) else
    (if v < 82345 then (.xor (.input ⟨1454,true⟩) (.input ⟨107,false⟩)) else
    (if v < 82346 then (.bank (.neg (.input ⟨111,false⟩)) (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.input ⟨1921,false⟩)) else (.conj (.xor (.input ⟨1449,true⟩) (.input ⟨1522,false⟩)) (.input ⟨1106,false⟩)))))))

private def part28 (v : Nat) : E :=
  if v < 82378 then
    (if v < 82362 then
    (if v < 82354 then
    (if v < 82352 then
    (if v < 82351 then (.xor (.input ⟨1454,true⟩) (.input ⟨113,false⟩)) else (.bank (.input ⟨117,false⟩) (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.input ⟨1926,false⟩))) else
    (if v < 82353 then (.conj (.xor (.input ⟨1450,true⟩) (.input ⟨1526,false⟩)) (.input ⟨1211,true⟩)) else (.side true 13 0 2 10))) else
    (if v < 82356 then
    (if v < 82355 then (.xor (.input ⟨1454,true⟩) (.input ⟨113,false⟩)) else (.bank (.xor (.input ⟨1454,true⟩) (.input ⟨25,true⟩)) (.neg (.input ⟨22,true⟩)) (.input ⟨296,true⟩))) else
    (if v < 82360 then (.conj (.xor (.input ⟨1450,true⟩) (.input ⟨1526,false⟩)) (.input ⟨1135,true⟩)) else
    (if v < 82361 then (.xor (.input ⟨1454,true⟩) (.input ⟨118,false⟩)) else (.bank (.xor (.input ⟨1454,true⟩) (.input ⟨25,true⟩)) (.input ⟨23,true⟩) (.input ⟨301,true⟩)))))) else
    (if v < 82372 then
    (if v < 82367 then
    (if v < 82366 then (.conj (.xor (.input ⟨1451,true⟩) (.input ⟨1529,false⟩)) (.input ⟨1240,false⟩)) else (.side true 13 0 2 11)) else
    (if v < 82371 then (.xor (.input ⟨1454,true⟩) (.input ⟨118,false⟩)) else (.bank (.neg (.input ⟨122,false⟩)) (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.input ⟨1930,false⟩)))) else
    (if v < 82375 then
    (if v < 82374 then (.conj (.xor (.input ⟨1451,true⟩) (.input ⟨1529,false⟩)) (.input ⟨1316,false⟩)) else (.bank (.input ⟨126,false⟩) (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.input ⟨1933,false⟩))) else
    (if v < 82376 then (.side true 13 0 2 12) else
    (if v < 82377 then (.bank (.xor (.input ⟨1454,true⟩) (.input ⟨25,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨305,true⟩)) else (.bank (.neg (.input ⟨126,false⟩)) (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.input ⟨1933,false⟩))))))) else
    (if v < 82517 then
    (if v < 82463 then
    (if v < 82458 then
    (if v < 82379 then (.side true 13 0 2 13) else (.bank (.xor (.input ⟨1454,true⟩) (.input ⟨25,true⟩)) (.input ⟨26,true⟩) (.input ⟨309,false⟩))) else
    (if v < 82459 then (.side true 13 1 2 6) else (.xor (.input ⟨1511,true⟩) (.input ⟨73,false⟩)))) else
    (if v < 82465 then
    (if v < 82464 then (.bank (.neg (.input ⟨77,false⟩)) (.neg (.xor (.input ⟨1511,true⟩) (.input ⟨129,false⟩))) (.input ⟨1900,false⟩)) else (.conj (.xor (.input ⟨1489,false⟩) (.input ⟨1496,false⟩)) (.input ⟨714,false⟩))) else
    (if v < 82467 then (.xor (.input ⟨1511,true⟩) (.input ⟨83,false⟩)) else
    (if v < 82468 then (.bank (.input ⟨87,false⟩) (.neg (.xor (.input ⟨1511,true⟩) (.input ⟨129,false⟩))) (.input ⟨1908,false⟩)) else (.conj (.xor (.input ⟨1497,false⟩) (.input ⟨1504,false⟩)) (.input ⟨819,true⟩)))))) else
    (if v < 82649 then
    (if v < 82521 then
    (if v < 82520 then (.side true 13 1 2 12) else (.side true 13 1 2 13)) else
    (if v < 82522 then (.bank (.xor (.input ⟨1511,true⟩) (.input ⟨93,true⟩)) (.input ⟨94,true⟩) (.input ⟨911,false⟩)) else (.bank (.input ⟨131,false⟩) (.neg (.xor (.input ⟨1511,true⟩) (.input ⟨129,false⟩))) (.input ⟨1936,true⟩)))) else
    (if v < 82653 then
    (if v < 82650 then (.side true 14 0 1 11) else (.xor (.input ⟨1552,true⟩) (.input ⟨119,false⟩))) else
    (if v < 82654 then (.bank (.neg (.input ⟨91,true⟩)) (.neg (.xor (.input ⟨1552,true⟩) (.input ⟨94,true⟩))) (.input ⟨904,false⟩)) else
    (if v < 82656 then (.conj (.xor (.input ⟨1556,true⟩) (.input ⟨1613,true⟩)) (.input ⟨1298,true⟩)) else (.xor (.input ⟨1552,true⟩) (.input ⟨123,false⟩)))))))

private def part29 (v : Nat) : E :=
  if v < 82872 then
    (if v < 82817 then
    (if v < 82674 then
    (if v < 82671 then
    (if v < 82658 then (.bank (.xor (.input ⟨1552,true⟩) (.input ⟨26,true⟩)) (.input ⟨24,true⟩) (.input ⟨306,true⟩)) else (.conj (.xor (.input ⟨1557,true⟩) (.input ⟨1614,true⟩)) (.input ⟨1346,false⟩))) else
    (if v < 82673 then (.side true 14 0 1 13) else (.bank (.neg (.input ⟨93,true⟩)) (.neg (.xor (.input ⟨1552,true⟩) (.input ⟨94,true⟩))) (.input ⟨911,false⟩)))) else
    (if v < 82814 then
    (if v < 82676 then (.side true 14 0 1 14) else (.bank (.input ⟨95,true⟩) (.neg (.xor (.input ⟨1552,true⟩) (.input ⟨94,true⟩))) (.input ⟨914,true⟩))) else
    (if v < 82815 then (.side true 14 0 2 13) else
    (if v < 82816 then (.bank (.xor (.input ⟨1559,true⟩) (.input ⟨26,true⟩)) (.neg (.input ⟨25,true⟩)) (.input ⟨309,true⟩)) else (.bank (.neg (.input ⟨129,false⟩)) (.neg (.xor (.input ⟨1559,true⟩) (.input ⟨131,false⟩))) (.input ⟨1936,false⟩)))))) else
    (if v < 82861 then
    (if v < 82858 then
    (if v < 82819 then (.side true 14 0 2 14) else (.bank (.input ⟨132,false⟩) (.neg (.xor (.input ⟨1559,true⟩) (.input ⟨131,false⟩))) (.input ⟨1938,true⟩))) else
    (if v < 82859 then (.side true 14 1 2 4) else (.xor (.input ⟨1616,true⟩) (.input ⟨51,false⟩)))) else
    (if v < 82865 then
    (if v < 82862 then (.bank (.xor (.input ⟨1616,true⟩) (.input ⟨94,true⟩)) (.neg (.input ⟨44,false⟩)) (.input ⟨859,true⟩)) else (.conj (.xor (.input ⟨1575,false⟩) (.input ⟨1582,false⟩)) (.input ⟨462,true⟩))) else
    (if v < 82866 then (.xor (.input ⟨1616,true⟩) (.input ⟨63,false⟩)) else
    (if v < 82871 then (.conj (.xor (.input ⟨1585,false⟩) (.input ⟨1592,false⟩)) (.input ⟨534,false⟩)) else (.side true 14 1 2 5)))))) else
    (if v < 82890 then
    (if v < 82880 then
    (if v < 82875 then
    (if v < 82874 then (.xor (.input ⟨1616,true⟩) (.input ⟨63,false⟩)) else (.bank (.xor (.input ⟨1616,true⟩) (.input ⟨94,true⟩)) (.neg (.input ⟨56,false⟩)) (.input ⟨869,true⟩))) else
    (if v < 82878 then (.conj (.xor (.input ⟨1585,false⟩) (.input ⟨1592,false⟩)) (.input ⟨567,true⟩)) else (.xor (.input ⟨1616,true⟩) (.input ⟨74,false⟩)))) else
    (if v < 82884 then
    (if v < 82881 then (.bank (.xor (.input ⟨1616,true⟩) (.input ⟨94,true⟩)) (.input ⟨67,false⟩) (.input ⟨878,true⟩)) else (.conj (.xor (.input ⟨1594,false⟩) (.input ⟨1601,false⟩)) (.input ⟨672,false⟩))) else
    (if v < 82885 then (.side true 14 1 2 6) else
    (if v < 82889 then (.xor (.input ⟨1616,true⟩) (.input ⟨74,false⟩)) else (.bank (.neg (.input ⟨77,false⟩)) (.neg (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩))) (.input ⟨1901,false⟩)))))) else
    (if v < 82961 then
    (if v < 82893 then
    (if v < 82891 then (.conj (.xor (.input ⟨1594,false⟩) (.input ⟨1601,false⟩)) (.input ⟨717,false⟩)) else (.xor (.input ⟨1616,true⟩) (.input ⟨84,false⟩))) else
    (if v < 82894 then (.bank (.input ⟨87,false⟩) (.neg (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩))) (.input ⟨1909,false⟩)) else
    (if v < 82959 then (.conj (.xor (.input ⟨1602,false⟩) (.input ⟨1609,false⟩)) (.input ⟨822,true⟩)) else (.side true 14 1 2 14)))) else
    (if v < 83211 then
    (if v < 83210 then (.bank (.input ⟨132,false⟩) (.neg (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩))) (.input ⟨1938,true⟩)) else (.side true 15 0 2 10)) else
    (if v < 83212 then (.xor (.input ⟨1664,true⟩) (.input ⟨115,false⟩)) else
    (if v < 83213 then (.bank (.xor (.input ⟨1664,true⟩) (.input ⟨27,true⟩)) (.neg (.input ⟨22,true⟩)) (.input ⟨298,true⟩)) else (.conj (.xor (.input ⟨1660,true⟩) (.input ⟨1736,false⟩)) (.input ⟨1137,true⟩)))))))

private def part30 (v : Nat) : E :=
  if v < 83406 then
    (if v < 83302 then
    (if v < 83294 then
    (if v < 83219 then
    (if v < 83218 then (.xor (.input ⟨1664,true⟩) (.input ⟨120,false⟩)) else (.bank (.xor (.input ⟨1664,true⟩) (.input ⟨27,true⟩)) (.input ⟨23,true⟩) (.input ⟨303,true⟩))) else
    (if v < 83258 then (.conj (.xor (.input ⟨1661,true⟩) (.input ⟨1739,false⟩)) (.input ⟨1242,false⟩)) else (.side true 15 0 2 14))) else
    (if v < 83297 then
    (if v < 83295 then (.side true 15 1 2 4) else (.xor (.input ⟨1721,true⟩) (.input ⟨52,false⟩))) else
    (if v < 83298 then (.bank (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.neg (.input ⟨44,false⟩)) (.input ⟨860,true⟩)) else
    (if v < 83301 then (.conj (.xor (.input ⟨1680,false⟩) (.input ⟨1687,false⟩)) (.input ⟨463,true⟩)) else (.xor (.input ⟨1721,true⟩) (.input ⟨64,false⟩)))))) else
    (if v < 83326 then
    (if v < 83321 then
    (if v < 83320 then (.conj (.xor (.input ⟨1690,false⟩) (.input ⟨1697,false⟩)) (.input ⟨535,false⟩)) else (.side true 15 1 2 6)) else
    (if v < 83325 then (.xor (.input ⟨1721,true⟩) (.input ⟨75,false⟩)) else (.bank (.neg (.input ⟨77,false⟩)) (.neg (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) (.input ⟨1902,false⟩)))) else
    (if v < 83329 then
    (if v < 83327 then (.conj (.xor (.input ⟨1699,false⟩) (.input ⟨1706,false⟩)) (.input ⟨719,false⟩)) else (.xor (.input ⟨1721,true⟩) (.input ⟨85,false⟩))) else
    (if v < 83330 then (.bank (.input ⟨87,false⟩) (.neg (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) (.input ⟨1910,false⟩)) else
    (if v < 83405 then (.conj (.xor (.input ⟨1707,false⟩) (.input ⟨1714,false⟩)) (.input ⟨824,true⟩)) else (.side true 15 1 2 14)))))) else
    (if v < 83529 then
    (if v < 83457 then
    (if v < 83453 then
    (if v < 83407 then (.bank (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.neg (.input ⟨94,true⟩)) (.input ⟨914,true⟩)) else (.bank (.neg (.input ⟨131,false⟩)) (.neg (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) (.input ⟨1938,false⟩))) else
    (if v < 83454 then (.side true 16 0 1 5) else (.xor (.input ⟨1762,true⟩) (.input ⟨65,false⟩)))) else
    (if v < 83460 then
    (if v < 83458 then (.bank (.neg (.input ⟨56,false⟩)) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨871,false⟩)) else (.conj (.xor (.input ⟨1759,true⟩) (.input ⟨1795,false⟩)) (.input ⟨569,true⟩))) else
    (if v < 83463 then (.xor (.input ⟨1762,true⟩) (.input ⟨76,false⟩)) else
    (if v < 83464 then (.bank (.input ⟨67,false⟩) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨880,false⟩)) else (.conj (.xor (.input ⟨1760,true⟩) (.input ⟨1804,false⟩)) (.input ⟨674,false⟩)))))) else
    (if v < 83537 then
    (if v < 83531 then
    (if v < 83530 then (.side true 16 0 1 12) else (.xor (.input ⟨1762,true⟩) (.input ⟨125,false⟩))) else
    (if v < 83532 then (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.neg (.input ⟨24,true⟩)) (.input ⟨308,true⟩)) else
    (if v < 83536 then (.conj (.xor (.input ⟨1767,true⟩) (.input ⟨1824,true⟩)) (.input ⟨1348,true⟩)) else (.xor (.input ⟨1762,true⟩) (.input ⟨128,false⟩))))) else
    (if v < 83539 then
    (if v < 83538 then (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨25,true⟩) (.input ⟨311,true⟩)) else (.conj (.xor (.input ⟨1768,true⟩) (.input ⟨1825,true⟩)) (.input ⟨1453,false⟩))) else
    (if v < 83540 then (.bank (.input ⟨93,true⟩) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨913,false⟩)) else
    (if v < 83541 then (.conj (.xor (.input ⟨1768,true⟩) (.input ⟨1825,true⟩)) (.input ⟨1510,false⟩)) else (.conj (.xor (.input ⟨1768,true⟩) (.input ⟨1825,true⟩)) (.input ⟨1532,true⟩)))))))

private def part31 (v : Nat) : E :=
  if v < 83632 then
    (if v < 83566 then
    (if v < 83556 then
    (if v < 83548 then
    (if v < 83543 then (.side true 16 0 1 13) else (.xor (.input ⟨1762,true⟩) (.input ⟨128,false⟩))) else
    (if v < 83555 then (.conj (.xor (.input ⟨1768,true⟩) (.input ⟨1825,true⟩)) (.input ⟨1532,false⟩)) else (.side true 16 0 1 14))) else
    (if v < 83558 then
    (if v < 83557 then (.xor (.input ⟨1762,true⟩) (.input ⟨130,false⟩)) else (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.neg (.input ⟨26,true⟩)) (.input ⟨313,true⟩))) else
    (if v < 83564 then (.conj (.xor (.input ⟨1769,true⟩) (.input ⟨1826,true⟩)) (.input ⟨1558,true⟩)) else
    (if v < 83565 then (.side true 16 0 1 15) else (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.neg (.input ⟨27,true⟩)) (.input ⟨314,true⟩)))))) else
    (if v < 83577 then
    (if v < 83569 then
    (if v < 83567 then (.bank (.neg (.input ⟨95,true⟩)) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨916,false⟩)) else (.side true 16 0 2 0)) else
    (if v < 83573 then (.conj (.input ⟨1743,false⟩) (.input ⟨223,true⟩)) else (.conj (.input ⟨1757,true⟩) (.input ⟨405,true⟩)))) else
    (if v < 83626 then
    (if v < 83622 then (.conj (.input ⟨1763,true⟩) (.input ⟨1007,true⟩)) else (.side true 16 0 2 9)) else
    (if v < 83630 then (.conj (.input ⟨1764,true⟩) (.input ⟨1112,false⟩)) else
    (if v < 83631 then (.conj (.input ⟨1765,true⟩) (.input ⟨1217,true⟩)) else (.side true 16 0 2 10)))))) else
    (if v < 83655 then
    (if v < 83644 then
    (if v < 83639 then
    (if v < 83633 then (.bank (.neg (.input ⟨28,true⟩)) (.neg (.input ⟨22,true⟩)) (.input ⟨299,true⟩)) else (.conj (.input ⟨1765,true⟩) (.input ⟨1138,true⟩))) else
    (if v < 83640 then (.conj (.input ⟨1766,true⟩) (.input ⟨1322,true⟩)) else (.side true 16 0 2 11))) else
    (if v < 83649 then
    (if v < 83648 then (.conj (.input ⟨1766,true⟩) (.input ⟨1322,false⟩)) else (.conj (.input ⟨1767,true⟩) (.input ⟨1427,true⟩))) else
    (if v < 83653 then (.side true 16 0 2 12) else
    (if v < 83654 then (.conj (.input ⟨1767,true⟩) (.input ⟨1427,false⟩)) else (.bank (.neg (.input ⟨28,true⟩)) (.input ⟨25,true⟩) (.input ⟨311,true⟩)))))) else
    (if v < 83752 then
    (if v < 83671 then
    (if v < 83667 then (.conj (.input ⟨1768,true⟩) (.input ⟨1453,false⟩)) else (.side true 16 0 2 14)) else
    (if v < 83672 then (.conj (.input ⟨1769,true⟩) (.input ⟨1637,false⟩)) else
    (if v < 83748 then (.bank (.neg (.input ⟨28,true⟩)) (.input ⟨27,true⟩) (.input ⟨314,true⟩)) else (.side true 16 1 2 11)))) else
    (if v < 83757 then
    (if v < 83756 then (.conj (.input ⟨1823,true⟩) (.input ⟨1322,false⟩)) else (.conj (.input ⟨1824,true⟩) (.input ⟨1427,true⟩))) else
    (if v < 83758 then (.side true 16 1 2 12) else
    (if v < 83765 then (.conj (.input ⟨1824,true⟩) (.input ⟨1348,true⟩)) else (.conj (.input ⟨1825,true⟩) (.input ⟨1532,true⟩)))))))

def signals (v : Nat) : E :=
  if v < 77440 then
    (if v < 74075 then
    (if v < 72841 then
    (if v < 67133 then
    (if v < 63684 then (part0 v) else (part1 v)) else
    (if v < 69778 then (part2 v) else (part3 v))) else
    (if v < 73755 then
    (if v < 73713 then (part4 v) else (part5 v)) else
    (if v < 73794 then (part6 v) else (part7 v)))) else
    (if v < 76046 then
    (if v < 75638 then
    (if v < 74925 then (part8 v) else (part9 v)) else
    (if v < 75706 then (part10 v) else (part11 v))) else
    (if v < 76410 then
    (if v < 76194 then (part12 v) else (part13 v)) else
    (if v < 77051 then (part14 v) else (part15 v))))) else
    (if v < 80883 then
    (if v < 79309 then
    (if v < 77795 then
    (if v < 77692 then (part16 v) else (part17 v)) else
    (if v < 78926 then (part18 v) else (part19 v))) else
    (if v < 79834 then
    (if v < 79717 then (part20 v) else (part21 v)) else
    (if v < 80096 then (part22 v) else (part23 v)))) else
    (if v < 82347 then
    (if v < 81606 then
    (if v < 81303 then (part24 v) else (part25 v)) else
    (if v < 82038 then (part26 v) else (part27 v))) else
    (if v < 83217 then
    (if v < 82657 then (part28 v) else (part29 v)) else
    (if v < 83542 then (part30 v) else (part31 v)))))

end Db666.ThetaT.LBatch.W.ClawTable
