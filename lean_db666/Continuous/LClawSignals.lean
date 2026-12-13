import LClawCheck

/-! Expressions for every auxiliary read by the K₁,₃ subcertificates. -/

namespace Db666.ThetaT.LBatch.Claw

open K13

set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

private def part0 (v : Nat) : E :=
  if v < 63611 then
    (if v < 63602 then
    (if v < 63597 then
    (if v < 63595 then
    (if v < 63594 then (.xor (.input ⟨228,false⟩) (.input ⟨20,true⟩)) else (.xor (.input ⟨228,false⟩) (.input ⟨15,true⟩))) else
    (if v < 63596 then (.xor (.input ⟨410,true⟩) (.input ⟨1,false⟩)) else (.xor (.input ⟨410,true⟩) (.input ⟨45,true⟩)))) else
    (if v < 63600 then
    (if v < 63599 then (.xor (.input ⟨512,true⟩) (.input ⟨540,false⟩)) else (.xor (.input ⟨515,true⟩) (.input ⟨57,true⟩))) else
    (if v < 63601 then (.xor (.input ⟨515,true⟩) (.input ⟨540,true⟩)) else (.xor (.input ⟨512,true⟩) (.input ⟨2,false⟩))))) else
    (if v < 63607 then
    (if v < 63605 then
    (if v < 63603 then (.xor (.input ⟨512,true⟩) (.input ⟨29,false⟩)) else (.xor (.input ⟨515,false⟩) (.input ⟨512,false⟩))) else
    (if v < 63606 then (.xor (.input ⟨540,false⟩) (.input ⟨29,false⟩)) else (.xor (.input ⟨617,true⟩) (.input ⟨645,false⟩)))) else
    (if v < 63609 then
    (if v < 63608 then (.xor (.input ⟨620,true⟩) (.input ⟨3,false⟩)) else (.xor (.input ⟨620,true⟩) (.input ⟨68,true⟩))) else
    (if v < 63610 then (.xor (.input ⟨620,true⟩) (.input ⟨645,true⟩)) else (.xor (.input ⟨617,true⟩) (.input ⟨3,false⟩)))))) else
    (if v < 63619 then
    (if v < 63615 then
    (if v < 63613 then
    (if v < 63612 then (.xor (.input ⟨617,true⟩) (.input ⟨30,false⟩)) else (.xor (.input ⟨620,false⟩) (.input ⟨617,false⟩))) else
    (if v < 63614 then (.xor (.input ⟨645,false⟩) (.input ⟨68,true⟩)) else (.xor (.input ⟨645,false⟩) (.input ⟨30,false⟩)))) else
    (if v < 63617 then
    (if v < 63616 then (.xor (.input ⟨722,true⟩) (.input ⟨750,false⟩)) else (.xor (.input ⟨725,true⟩) (.input ⟨4,false⟩))) else
    (if v < 63618 then (.xor (.input ⟨725,true⟩) (.input ⟨78,true⟩)) else (.xor (.input ⟨725,true⟩) (.input ⟨750,true⟩))))) else
    (if v < 63623 then
    (if v < 63621 then
    (if v < 63620 then (.xor (.input ⟨722,true⟩) (.input ⟨4,false⟩)) else (.xor (.input ⟨722,true⟩) (.input ⟨31,false⟩))) else
    (if v < 63622 then (.xor (.input ⟨725,false⟩) (.input ⟨722,false⟩)) else (.xor (.input ⟨750,false⟩) (.input ⟨78,true⟩)))) else
    (if v < 63625 then
    (if v < 63624 then (.xor (.input ⟨750,false⟩) (.input ⟨31,false⟩)) else (.xor (.input ⟨826,true⟩) (.input ⟨842,false⟩))) else
    (if v < 63627 then (.xor (.input ⟨830,true⟩) (.input ⟨5,false⟩)) else (.xor (.input ⟨830,true⟩) (.input ⟨842,true⟩))))))

private def part1 (v : Nat) : E :=
  if v < 63701 then
    (if v < 63689 then
    (if v < 63632 then
    (if v < 63630 then
    (if v < 63629 then (.xor (.input ⟨826,true⟩) (.input ⟨5,false⟩)) else (.xor (.input ⟨826,true⟩) (.input ⟨32,false⟩))) else
    (if v < 63631 then (.xor (.input ⟨830,false⟩) (.input ⟨826,false⟩)) else (.xor (.input ⟨842,false⟩) (.input ⟨88,true⟩)))) else
    (if v < 63682 then
    (if v < 63680 then (.xor (.input ⟨842,false⟩) (.input ⟨32,false⟩)) else (.xor (.input ⟨1639,true⟩) (.input ⟨1670,false⟩))) else
    (if v < 63686 then (.xor (.input ⟨1645,true⟩) (.input ⟨102,false⟩)) else (.xor (.input ⟨1645,false⟩) (.input ⟨1639,false⟩))))) else
    (if v < 63695 then
    (if v < 63692 then
    (if v < 63691 then (.xor (.input ⟨1744,true⟩) (.input ⟨1775,false⟩)) else (.xor (.input ⟨1750,true⟩) (.input ⟨103,false⟩))) else
    (if v < 63693 then (.xor (.input ⟨1750,true⟩) (.input ⟨1775,true⟩)) else (.xor (.input ⟨1744,true⟩) (.input ⟨13,false⟩)))) else
    (if v < 63699 then
    (if v < 63698 then (.xor (.input ⟨1750,false⟩) (.input ⟨1744,false⟩)) else (.xor (.input ⟨1848,true⟩) (.input ⟨1865,false⟩))) else
    (if v < 63700 then (.xor (.input ⟨1853,true⟩) (.input ⟨14,false⟩)) else (.xor (.input ⟨1853,true⟩) (.input ⟨104,false⟩)))))) else
    (if v < 63743 then
    (if v < 63736 then
    (if v < 63704 then
    (if v < 63702 then (.xor (.input ⟨1853,true⟩) (.input ⟨1865,true⟩)) else (.xor (.input ⟨1848,true⟩) (.input ⟨14,false⟩))) else
    (if v < 63706 then (.xor (.input ⟨1853,false⟩) (.input ⟨1848,false⟩)) else (.xor (.input ⟨1865,false⟩) (.input ⟨41,false⟩)))) else
    (if v < 63741 then
    (if v < 63737 then (.xor (.input ⟨261,false⟩) (.input ⟨226,true⟩)) else (.xor (.input ⟨616,true⟩) (.input ⟨633,false⟩))) else
    (if v < 63742 then (.bank (.neg (.xor (.input ⟨617,true⟩) (.input ⟨30,false⟩))) (.neg (.xor (.input ⟨228,false⟩) (.input ⟨15,true⟩))) (.input ⟨316,false⟩)) else (.xor (.input ⟨616,true⟩) (.input ⟨630,false⟩))))) else
    (if v < 63759 then
    (if v < 63745 then
    (if v < 63744 then (.conj (.xor (.input ⟨261,false⟩) (.input ⟨226,true⟩)) (.xor (.input ⟨616,true⟩) (.input ⟨630,false⟩))) else (.xor (.input ⟨228,false⟩) (.input ⟨617,true⟩))) else
    (if v < 63753 then (.xor (.neg (.xor (.input ⟨228,false⟩) (.input ⟨617,true⟩))) (.input ⟨18,true⟩)) else (.xor (.input ⟨270,false⟩) (.input ⟨227,true⟩)))) else
    (if v < 63869 then
    (if v < 63770 then (.xor (.input ⟨721,true⟩) (.input ⟨735,false⟩)) else (.bank (.neg (.xor (.input ⟨826,true⟩) (.input ⟨32,false⟩))) (.neg (.xor (.input ⟨228,false⟩) (.input ⟨15,true⟩))) (.input ⟨318,false⟩))) else
    (if v < 63870 then (.bank (.xor (.input ⟨228,false⟩) (.input ⟨20,true⟩)) (.neg (.xor (.input ⟨1645,true⟩) (.input ⟨102,false⟩))) (.input ⟨927,true⟩)) else
    (if v < 63871 then (.xor (.input ⟨285,true⟩) (.input ⟨235,true⟩)) else (.xor (.input ⟨1638,true⟩) (.input ⟨1658,false⟩)))))))

private def part2 (v : Nat) : E :=
  if v < 64016 then
    (if v < 63932 then
    (if v < 63887 then
    (if v < 63882 then
    (if v < 63874 then (.conj (.xor (.input ⟨285,true⟩) (.input ⟨235,true⟩)) (.xor (.input ⟨1638,true⟩) (.input ⟨1658,false⟩))) else (.xor (.neg (.xor (.input ⟨228,false⟩) (.input ⟨1645,true⟩))) (.input ⟨27,true⟩))) else
    (if v < 63886 then (.xor (.input ⟨1658,false⟩) (.input ⟨1652,false⟩)) else (.bank (.xor (.input ⟨228,false⟩) (.input ⟨20,true⟩)) (.neg (.xor (.input ⟨1750,true⟩) (.input ⟨103,false⟩))) (.input ⟨928,true⟩)))) else
    (if v < 63889 then
    (if v < 63888 then (.xor (.input ⟨286,true⟩) (.input ⟨236,true⟩)) else (.xor (.input ⟨1743,true⟩) (.input ⟨1763,false⟩))) else
    (if v < 63891 then (.conj (.xor (.input ⟨286,true⟩) (.input ⟨236,true⟩)) (.xor (.input ⟨1743,true⟩) (.input ⟨1763,false⟩))) else (.xor (.neg (.xor (.input ⟨228,false⟩) (.input ⟨1750,true⟩))) (.input ⟨28,true⟩))))) else
    (if v < 63990 then
    (if v < 63988 then
    (if v < 63933 then (.conj (.input ⟨270,true⟩) (.xor (.input ⟨721,true⟩) (.input ⟨735,false⟩))) else (.xor (.input ⟨722,true⟩) (.input ⟨19,true⟩))) else
    (if v < 63989 then (.bank (.xor (.input ⟨1670,false⟩) (.input ⟨102,false⟩)) (.input ⟨20,true⟩) (.input ⟨927,false⟩)) else (.conj (.input ⟨285,false⟩) (.xor (.input ⟨1658,false⟩) (.input ⟨1652,false⟩))))) else
    (if v < 64014 then
    (if v < 64013 then (.xor (.input ⟨1670,false⟩) (.input ⟨27,true⟩)) else (.conj (.input ⟨226,false⟩) (.xor (.input ⟨616,true⟩) (.input ⟨633,false⟩)))) else
    (if v < 64015 then (.xor (.input ⟨620,true⟩) (.input ⟨18,true⟩)) else (.bank (.neg (.xor (.input ⟨617,true⟩) (.input ⟨30,false⟩))) (.input ⟨15,true⟩) (.input ⟨316,false⟩)))))) else
    (if v < 64112 then
    (if v < 64106 then
    (if v < 64094 then
    (if v < 64017 then (.conj (.input ⟨226,false⟩) (.xor (.input ⟨616,true⟩) (.input ⟨630,false⟩))) else (.xor (.input ⟨617,true⟩) (.input ⟨18,true⟩))) else
    (if v < 64101 then (.bank (.neg (.xor (.input ⟨1865,false⟩) (.input ⟨41,false⟩))) (.input ⟨15,true⟩) (.input ⟨327,false⟩)) else (.xor (.input ⟨407,true⟩) (.input ⟨435,false⟩)))) else
    (if v < 64109 then
    (if v < 64108 then (.bank (.xor (.input ⟨410,true⟩) (.input ⟨1,false⟩)) (.xor (.input ⟨617,true⟩) (.input ⟨3,false⟩)) (.input ⟨134,true⟩)) else (.conj (.xor (.input ⟨407,true⟩) (.input ⟨435,false⟩)) (.xor (.input ⟨618,true⟩) (.input ⟨643,true⟩)))) else
    (if v < 64110 then (.xor (.input ⟨410,true⟩) (.input ⟨617,true⟩)) else (.xor (.neg (.xor (.input ⟨410,true⟩) (.input ⟨617,true⟩))) (.input ⟨42,true⟩))))) else
    (if v < 64306 then
    (if v < 64282 then
    (if v < 64265 then (.xor (.input ⟨656,false⟩) (.input ⟨643,true⟩)) else (.xor (.input ⟨418,true⟩) (.input ⟨473,true⟩))) else
    (if v < 64305 then (.xor (.input ⟨419,true⟩) (.input ⟨474,true⟩)) else (.conj (.input ⟨407,false⟩) (.xor (.input ⟨656,false⟩) (.input ⟨643,true⟩))))) else
    (if v < 64511 then
    (if v < 64393 then (.xor (.input ⟨645,false⟩) (.input ⟨42,true⟩)) else (.bank (.input ⟨45,true⟩) (.neg (.xor (.input ⟨515,true⟩) (.input ⟨57,true⟩))) (.input ⟨930,true⟩))) else
    (if v < 64640 then (.xor (.input ⟨828,true⟩) (.input ⟨863,false⟩)) else (.xor (.input ⟨523,true⟩) (.input ⟨578,true⟩))))))

private def part3 (v : Nat) : E :=
  if v < 64989 then
    (if v < 64968 then
    (if v < 64692 then
    (if v < 64690 then
    (if v < 64672 then (.xor (.input ⟨1850,true⟩) (.input ⟨1886,false⟩)) else (.bank (.xor (.input ⟨512,true⟩) (.input ⟨2,false⟩)) (.xor (.input ⟨620,true⟩) (.input ⟨3,false⟩)) (.input ⟨146,true⟩))) else
    (if v < 64691 then (.bank (.xor (.input ⟨512,true⟩) (.input ⟨2,false⟩)) (.xor (.input ⟨830,true⟩) (.input ⟨5,false⟩)) (.input ⟨148,true⟩)) else (.xor (.input ⟨514,true⟩) (.input ⟨539,true⟩)))) else
    (if v < 64829 then
    (if v < 64694 then (.conj (.xor (.input ⟨514,true⟩) (.input ⟨539,true⟩)) (.xor (.input ⟨828,true⟩) (.input ⟨863,false⟩))) else (.xor (.neg (.xor (.input ⟨512,true⟩) (.input ⟨830,true⟩))) (.input ⟨56,true⟩))) else
    (if v < 64955 then (.bank (.neg (.xor (.input ⟨617,true⟩) (.input ⟨30,false⟩))) (.neg (.xor (.input ⟨540,false⟩) (.input ⟨29,false⟩))) (.input ⟨328,false⟩)) else (.xor (.input ⟨578,true⟩) (.input ⟨548,true⟩))))) else
    (if v < 64972 then
    (if v < 64970 then
    (if v < 64969 then (.bank (.xor (.input ⟨540,false⟩) (.input ⟨57,true⟩)) (.neg (.xor (.input ⟨1853,true⟩) (.input ⟨104,false⟩))) (.input ⟨952,true⟩)) else (.xor (.input ⟨579,true⟩) (.input ⟨549,true⟩))) else
    (if v < 64971 then (.conj (.xor (.input ⟨579,true⟩) (.input ⟨549,true⟩)) (.xor (.input ⟨1850,true⟩) (.input ⟨1886,false⟩))) else (.xor (.input ⟨540,false⟩) (.input ⟨1853,true⟩)))) else
    (if v < 64985 then
    (if v < 64984 then (.xor (.neg (.xor (.input ⟨540,false⟩) (.input ⟨1853,true⟩))) (.input ⟨66,true⟩)) else (.bank (.xor (.input ⟨620,true⟩) (.input ⟨3,false⟩)) (.xor (.input ⟨722,true⟩) (.input ⟨4,false⟩)) (.input ⟨158,true⟩))) else
    (if v < 64988 then (.bank (.xor (.input ⟨750,false⟩) (.input ⟨78,true⟩)) (.neg (.xor (.input ⟨620,true⟩) (.input ⟨68,true⟩))) (.input ⟨953,false⟩)) else (.xor (.input ⟨619,true⟩) (.input ⟨666,false⟩)))))) else
    (if v < 65279 then
    (if v < 65154 then
    (if v < 65141 then
    (if v < 65124 then (.xor (.input ⟨829,true⟩) (.input ⟨872,false⟩)) else (.xor (.input ⟨1747,true⟩) (.input ⟨1772,true⟩))) else
    (if v < 65150 then (.xor (.input ⟨1851,true⟩) (.input ⟨1863,true⟩)) else (.bank (.xor (.input ⟨617,true⟩) (.input ⟨3,false⟩)) (.xor (.input ⟨725,true⟩) (.input ⟨4,false⟩)) (.input ⟨158,true⟩)))) else
    (if v < 65156 then
    (if v < 65155 then (.bank (.xor (.input ⟨617,true⟩) (.input ⟨3,false⟩)) (.xor (.input ⟨830,true⟩) (.input ⟨5,false⟩)) (.input ⟨159,true⟩)) else (.xor (.input ⟨619,true⟩) (.input ⟨644,true⟩))) else
    (if v < 65158 then (.conj (.xor (.input ⟨619,true⟩) (.input ⟨644,true⟩)) (.xor (.input ⟨829,true⟩) (.input ⟨872,false⟩))) else (.xor (.neg (.xor (.input ⟨617,true⟩) (.input ⟨830,true⟩))) (.input ⟨67,true⟩))))) else
    (if v < 65286 then
    (if v < 65284 then
    (if v < 65283 then (.xor (.input ⟨629,true⟩) (.input ⟨654,true⟩)) else (.bank (.xor (.input ⟨617,true⟩) (.input ⟨3,false⟩)) (.xor (.input ⟨1848,true⟩) (.input ⟨14,false⟩)) (.input ⟨168,true⟩))) else
    (if v < 65285 then (.bank (.neg (.xor (.input ⟨1848,true⟩) (.input ⟨41,false⟩))) (.neg (.xor (.input ⟨617,true⟩) (.input ⟨30,false⟩))) (.input ⟨350,false⟩)) else (.conj (.xor (.input ⟨629,true⟩) (.input ⟨654,true⟩)) (.xor (.input ⟨1851,true⟩) (.input ⟨1863,true⟩))))) else
    (if v < 65288 then
    (if v < 65287 then (.xor (.input ⟨617,true⟩) (.input ⟨1848,true⟩)) else (.xor (.neg (.xor (.input ⟨617,true⟩) (.input ⟨1848,true⟩))) (.input ⟨77,true⟩))) else
    (if v < 65289 then (.bank (.neg (.xor (.input ⟨1865,false⟩) (.input ⟨41,false⟩))) (.neg (.xor (.input ⟨617,true⟩) (.input ⟨30,false⟩))) (.input ⟨350,false⟩)) else
    (if v < 65290 then (.conj (.xor (.input ⟨629,true⟩) (.input ⟨654,true⟩)) (.xor (.input ⟨1895,false⟩) (.input ⟨1863,true⟩))) else (.xor (.input ⟨617,true⟩) (.input ⟨1865,false⟩)))))))

private def part4 (v : Nat) : E :=
  if v < 67467 then
    (if v < 65823 then
    (if v < 65295 then
    (if v < 65293 then
    (if v < 65292 then (.xor (.neg (.xor (.input ⟨617,true⟩) (.input ⟨1865,false⟩))) (.input ⟨77,true⟩)) else (.bank (.xor (.input ⟨645,false⟩) (.input ⟨68,true⟩)) (.neg (.xor (.input ⟨725,true⟩) (.input ⟨78,true⟩))) (.input ⟨953,true⟩))) else
    (if v < 65294 then (.bank (.neg (.xor (.input ⟨722,true⟩) (.input ⟨31,false⟩))) (.neg (.xor (.input ⟨645,false⟩) (.input ⟨30,false⟩))) (.input ⟨340,false⟩)) else (.bank (.xor (.input ⟨645,false⟩) (.input ⟨68,true⟩)) (.xor (.input ⟨750,false⟩) (.input ⟨78,true⟩)) (.input ⟨953,true⟩)))) else
    (if v < 65713 then
    (if v < 65569 then (.bank (.neg (.xor (.input ⟨750,false⟩) (.input ⟨31,false⟩))) (.neg (.xor (.input ⟨645,false⟩) (.input ⟨30,false⟩))) (.input ⟨340,false⟩)) else (.xor (.input ⟨1852,true⟩) (.input ⟨1903,false⟩))) else
    (if v < 65714 then (.bank (.xor (.input ⟨750,false⟩) (.input ⟨78,true⟩)) (.xor (.input ⟨842,false⟩) (.input ⟨88,true⟩)) (.input ⟨963,true⟩)) else (.bank (.neg (.xor (.input ⟨842,false⟩) (.input ⟨32,false⟩))) (.neg (.xor (.input ⟨750,false⟩) (.input ⟨31,false⟩))) (.input ⟨351,false⟩))))) else
    (if v < 65827 then
    (if v < 65825 then
    (if v < 65824 then (.bank (.xor (.input ⟨750,false⟩) (.input ⟨78,true⟩)) (.neg (.xor (.input ⟨1853,true⟩) (.input ⟨104,false⟩))) (.input ⟨971,true⟩)) else (.xor (.input ⟨789,true⟩) (.input ⟨759,true⟩))) else
    (if v < 65826 then (.conj (.xor (.input ⟨789,true⟩) (.input ⟨759,true⟩)) (.xor (.input ⟨1852,true⟩) (.input ⟨1903,false⟩))) else (.xor (.input ⟨750,false⟩) (.input ⟨1853,true⟩)))) else
    (if v < 67403 then
    (if v < 66305 then (.xor (.neg (.xor (.input ⟨750,false⟩) (.input ⟨1853,true⟩))) (.input ⟨87,true⟩)) else (.xor (.input ⟨1854,true⟩) (.input ⟨1911,true⟩))) else
    (if v < 67465 then (.xor (.input ⟨1860,true⟩) (.input ⟨1917,true⟩)) else (.side false 1 1 2 1))))) else
    (if v < 67492 then
    (if v < 67482 then
    (if v < 67469 then
    (if v < 67468 then (.bank (.neg (.input ⟨32,false⟩)) (.neg (.xor (.input ⟨228,false⟩) (.input ⟨15,true⟩))) (.input ⟨318,false⟩)) else (.bank (.xor (.input ⟨228,false⟩) (.input ⟨20,true⟩)) (.neg (.input ⟨104,false⟩)) (.input ⟨929,true⟩))) else
    (if v < 67481 then (.bank (.neg (.input ⟨41,false⟩)) (.neg (.xor (.input ⟨228,false⟩) (.input ⟨15,true⟩))) (.input ⟨327,false⟩)) else (.side false 1 1 2 5))) else
    (if v < 67487 then
    (if v < 67486 then (.xor (.input ⟨228,false⟩) (.input ⟨17,true⟩)) else (.bank (.neg (.input ⟨29,false⟩)) (.neg (.xor (.input ⟨228,false⟩) (.input ⟨15,true⟩))) (.input ⟨315,false⟩))) else
    (if v < 67488 then (.conj (.xor (.input ⟨251,false⟩) (.input ⟨225,true⟩)) (.input ⟨525,false⟩)) else (.xor (.input ⟨228,false⟩) (.input ⟨18,true⟩))))) else
    (if v < 67509 then
    (if v < 67507 then
    (if v < 67493 then (.bank (.input ⟨30,false⟩) (.neg (.xor (.input ⟨228,false⟩) (.input ⟨15,true⟩))) (.input ⟨316,false⟩)) else (.conj (.xor (.input ⟨261,false⟩) (.input ⟨226,true⟩)) (.input ⟨630,true⟩))) else
    (if v < 67508 then (.side false 1 1 2 7) else (.xor (.input ⟨228,false⟩) (.input ⟨19,true⟩)))) else
    (if v < 67511 then
    (if v < 67510 then (.conj (.xor (.input ⟨270,false⟩) (.input ⟨227,true⟩)) (.input ⟨721,true⟩)) else (.bank (.xor (.input ⟨228,false⟩) (.input ⟨20,true⟩)) (.neg (.input ⟨78,true⟩)) (.input ⟨920,true⟩))) else
    (if v < 67512 then (.conj (.xor (.input ⟨270,false⟩) (.input ⟨227,true⟩)) (.input ⟨738,false⟩)) else (.bank (.neg (.input ⟨31,false⟩)) (.neg (.xor (.input ⟨228,false⟩) (.input ⟨15,true⟩))) (.input ⟨317,false⟩))))))

private def part5 (v : Nat) : E :=
  if v < 67962 then
    (if v < 67739 then
    (if v < 67721 then
    (if v < 67515 then
    (if v < 67514 then (.conj (.xor (.input ⟨270,false⟩) (.input ⟨227,true⟩)) (.input ⟨735,false⟩)) else (.bank (.xor (.input ⟨228,false⟩) (.input ⟨20,true⟩)) (.input ⟨88,true⟩) (.input ⟨921,true⟩))) else
    (if v < 67719 then (.bank (.input ⟨32,false⟩) (.neg (.xor (.input ⟨228,false⟩) (.input ⟨15,true⟩))) (.input ⟨318,false⟩)) else (.side false 1 0 2 4))) else
    (if v < 67735 then
    (if v < 67722 then (.conj (.input ⟨224,false⟩) (.input ⟨406,true⟩)) else (.conj (.input ⟨225,false⟩) (.input ⟨511,false⟩))) else
    (if v < 67738 then (.side false 1 0 2 6) else (.bank (.neg (.input ⟨30,false⟩)) (.input ⟨15,true⟩) (.input ⟨316,false⟩))))) else
    (if v < 67840 then
    (if v < 67836 then
    (if v < 67835 then (.conj (.input ⟨226,false⟩) (.input ⟨630,false⟩)) else (.side false 3 0 1 4)) else
    (if v < 67838 then (.bank (.xor (.input ⟨410,true⟩) (.input ⟨1,false⟩)) (.input ⟨2,false⟩) (.input ⟨133,true⟩)) else (.side false 3 0 1 5))) else
    (if v < 67842 then
    (if v < 67841 then (.bank (.neg (.input ⟨57,true⟩)) (.neg (.xor (.input ⟨410,true⟩) (.input ⟨45,true⟩))) (.input ⟨930,false⟩)) else (.xor (.input ⟨410,true⟩) (.input ⟨42,true⟩))) else
    (if v < 67843 then (.bank (.xor (.input ⟨410,true⟩) (.input ⟨1,false⟩)) (.input ⟨3,false⟩) (.input ⟨134,true⟩)) else (.conj (.xor (.input ⟨407,true⟩) (.input ⟨435,false⟩)) (.input ⟨618,false⟩)))))) else
    (if v < 67990 then
    (if v < 67970 then
    (if v < 67968 then
    (if v < 67963 then (.side false 3 0 1 16) else (.xor (.input ⟨410,true⟩) (.input ⟨53,true⟩))) else
    (if v < 67969 then (.conj (.xor (.input ⟨418,true⟩) (.input ⟨473,true⟩)) (.input ⟨1770,true⟩)) else (.xor (.input ⟨410,true⟩) (.input ⟨54,true⟩)))) else
    (if v < 67988 then
    (if v < 67971 then (.bank (.xor (.input ⟨410,true⟩) (.input ⟨1,false⟩)) (.input ⟨14,false⟩) (.input ⟨145,true⟩)) else (.conj (.xor (.input ⟨419,true⟩) (.input ⟨474,true⟩)) (.input ⟨1849,false⟩))) else
    (if v < 67989 then (.side false 3 0 2 5) else (.bank (.input ⟨1,false⟩) (.neg (.input ⟨2,false⟩)) (.input ⟨133,true⟩))))) else
    (if v < 68182 then
    (if v < 68103 then
    (if v < 67991 then (.bank (.input ⟨1,false⟩) (.input ⟨3,false⟩) (.input ⟨134,true⟩)) else (.conj (.input ⟨407,false⟩) (.input ⟨618,false⟩))) else
    (if v < 68104 then (.side false 3 1 2 6) else (.conj (.input ⟨435,true⟩) (.input ⟨618,true⟩)))) else
    (if v < 68187 then
    (if v < 68186 then (.side false 3 1 2 16) else (.conj (.input ⟨473,false⟩) (.input ⟨1770,true⟩))) else
    (if v < 68325 then (.conj (.input ⟨474,false⟩) (.input ⟨1849,false⟩)) else
    (if v < 68326 then (.side false 4 0 1 16) else (.xor (.input ⟨515,true⟩) (.input ⟨65,true⟩)))))))

private def part6 (v : Nat) : E :=
  if v < 68788 then
    (if v < 68663 then
    (if v < 68625 then
    (if v < 68620 then
    (if v < 68619 then (.conj (.xor (.input ⟨523,true⟩) (.input ⟨578,true⟩)) (.input ⟨1771,true⟩)) else (.side false 4 1 2 16)) else
    (if v < 68624 then (.xor (.input ⟨540,false⟩) (.input ⟨65,true⟩)) else (.bank (.neg (.input ⟨40,false⟩)) (.neg (.xor (.input ⟨540,false⟩) (.input ⟨29,false⟩))) (.input ⟨338,false⟩)))) else
    (if v < 68660 then
    (if v < 68657 then (.conj (.xor (.input ⟨578,true⟩) (.input ⟨548,true⟩)) (.input ⟨1771,true⟩)) else (.side false 5 0 1 5)) else
    (if v < 68662 then (.side false 5 0 1 6) else (.bank (.input ⟨78,true⟩) (.neg (.xor (.input ⟨620,true⟩) (.input ⟨68,true⟩))) (.input ⟨953,false⟩))))) else
    (if v < 68774 then
    (if v < 68667 then
    (if v < 68666 then (.side false 5 0 1 7) else (.xor (.input ⟨620,true⟩) (.input ⟨67,true⟩))) else
    (if v < 68668 then (.bank (.xor (.input ⟨620,true⟩) (.input ⟨3,false⟩)) (.input ⟨5,false⟩) (.input ⟨159,true⟩)) else (.conj (.xor (.input ⟨619,true⟩) (.input ⟨666,false⟩)) (.input ⟨829,false⟩)))) else
    (if v < 68778 then
    (if v < 68775 then (.side false 5 0 2 1) else (.xor (.input ⟨617,true⟩) (.input ⟨18,false⟩))) else
    (if v < 68785 then (.conj (.xor (.input ⟨616,true⟩) (.input ⟨630,false⟩)) (.input ⟨261,false⟩)) else (.xor (.input ⟨617,true⟩) (.input ⟨77,true⟩)))))) else
    (if v < 68912 then
    (if v < 68803 then
    (if v < 68800 then
    (if v < 68798 then (.conj (.xor (.input ⟨629,true⟩) (.input ⟨654,true⟩)) (.input ⟨1895,false⟩)) else (.side false 5 0 2 5)) else
    (if v < 68801 then (.bank (.neg (.input ⟨29,false⟩)) (.neg (.xor (.input ⟨617,true⟩) (.input ⟨30,false⟩))) (.input ⟨328,true⟩)) else (.side false 5 0 2 6))) else
    (if v < 68910 then
    (if v < 68903 then (.bank (.input ⟨31,false⟩) (.neg (.xor (.input ⟨617,true⟩) (.input ⟨30,false⟩))) (.input ⟨340,false⟩)) else (.side false 5 0 2 16)) else
    (if v < 68911 then (.xor (.input ⟨617,true⟩) (.input ⟨77,true⟩)) else (.bank (.xor (.input ⟨617,true⟩) (.input ⟨3,false⟩)) (.input ⟨14,false⟩) (.input ⟨168,true⟩))))) else
    (if v < 68937 then
    (if v < 68935 then
    (if v < 68934 then (.conj (.xor (.input ⟨629,true⟩) (.input ⟨654,true⟩)) (.input ⟨1851,false⟩)) else (.side false 5 1 2 4)) else
    (if v < 68936 then (.xor (.input ⟨645,false⟩) (.input ⟨42,false⟩)) else (.bank (.xor (.input ⟨645,false⟩) (.input ⟨68,true⟩)) (.neg (.input ⟨45,true⟩)) (.input ⟨931,false⟩)))) else
    (if v < 68941 then
    (if v < 68939 then (.conj (.xor (.input ⟨656,false⟩) (.input ⟨643,true⟩)) (.input ⟨435,false⟩)) else (.bank (.xor (.input ⟨645,false⟩) (.input ⟨68,true⟩)) (.input ⟨57,true⟩) (.input ⟨942,false⟩))) else
    (if v < 68943 then (.side false 5 1 2 5) else (.bank (.neg (.input ⟨29,false⟩)) (.neg (.xor (.input ⟨645,false⟩) (.input ⟨30,false⟩))) (.input ⟨328,true⟩))))))

private def part7 (v : Nat) : E :=
  if v < 69763 then
    (if v < 69378 then
    (if v < 69233 then
    (if v < 69092 then
    (if v < 68946 then (.side false 5 1 2 6) else (.bank (.input ⟨31,false⟩) (.neg (.xor (.input ⟨645,false⟩) (.input ⟨30,false⟩))) (.input ⟨340,false⟩))) else
    (if v < 69093 then (.side false 6 0 1 6) else (.bank (.xor (.input ⟨725,true⟩) (.input ⟨4,false⟩)) (.neg (.input ⟨3,false⟩)) (.input ⟨158,false⟩)))) else
    (if v < 69376 then
    (if v < 69234 then (.side false 6 0 2 6) else (.bank (.xor (.input ⟨722,true⟩) (.input ⟨4,false⟩)) (.neg (.input ⟨3,false⟩)) (.input ⟨158,false⟩))) else
    (if v < 69377 then (.side false 6 1 2 6) else (.bank (.xor (.input ⟨750,false⟩) (.input ⟨78,true⟩)) (.neg (.input ⟨68,true⟩)) (.input ⟨953,false⟩))))) else
    (if v < 69507 then
    (if v < 69501 then
    (if v < 69500 then (.bank (.neg (.input ⟨30,false⟩)) (.neg (.xor (.input ⟨750,false⟩) (.input ⟨31,false⟩))) (.input ⟨340,true⟩)) else (.side false 7 0 1 5)) else
    (if v < 69506 then (.xor (.input ⟨830,true⟩) (.input ⟨56,false⟩)) else (.conj (.xor (.input ⟨828,true⟩) (.input ⟨863,false⟩)) (.input ⟨539,true⟩)))) else
    (if v < 69509 then
    (if v < 69508 then (.xor (.input ⟨830,true⟩) (.input ⟨67,false⟩)) else (.bank (.xor (.input ⟨830,true⟩) (.input ⟨5,false⟩)) (.input ⟨3,false⟩) (.input ⟨159,false⟩))) else
    (if v < 69762 then (.conj (.xor (.input ⟨829,true⟩) (.input ⟨872,false⟩)) (.input ⟨619,false⟩)) else (.side false 7 1 2 1))))) else
    (if v < 73287 then
    (if v < 73027 then
    (if v < 73025 then
    (if v < 73024 then (.bank (.neg (.input ⟨15,true⟩)) (.neg (.xor (.input ⟨842,false⟩) (.input ⟨32,false⟩))) (.input ⟨318,true⟩)) else (.side false 16 0 2 6)) else
    (if v < 73026 then (.xor (.input ⟨1744,true⟩) (.input ⟨76,false⟩)) else (.bank (.xor (.input ⟨1744,true⟩) (.input ⟨13,false⟩)) (.neg (.input ⟨3,false⟩)) (.input ⟨167,false⟩)))) else
    (if v < 73127 then
    (if v < 73126 then (.conj (.xor (.input ⟨1747,true⟩) (.input ⟨1772,true⟩)) (.input ⟨628,true⟩)) else (.side false 16 0 2 16)) else
    (if v < 73268 then (.bank (.xor (.input ⟨1744,true⟩) (.input ⟨13,false⟩)) (.input ⟨14,false⟩) (.input ⟨223,true⟩)) else (.side false 16 1 2 16)))) else
    (if v < 73307 then
    (if v < 73293 then
    (if v < 73288 then (.side false 17 0 1 5) else (.xor (.input ⟨1853,true⟩) (.input ⟨66,false⟩))) else
    (if v < 73300 then (.conj (.xor (.input ⟨1850,true⟩) (.input ⟨1886,false⟩)) (.input ⟨549,true⟩)) else (.side false 17 0 1 6))) else
    (if v < 73311 then
    (if v < 73310 then (.xor (.input ⟨1853,true⟩) (.input ⟨87,false⟩)) else (.bank (.input ⟨78,true⟩) (.neg (.xor (.input ⟨1853,true⟩) (.input ⟨104,false⟩))) (.input ⟨971,true⟩))) else
    (if v < 73312 then (.conj (.xor (.input ⟨1852,true⟩) (.input ⟨1903,false⟩)) (.input ⟨789,false⟩)) else
    (if v < 73322 then (.conj (.xor (.input ⟨1852,true⟩) (.input ⟨1903,false⟩)) (.input ⟨759,false⟩)) else (.side false 17 0 1 9))))))

private def part8 (v : Nat) : E :=
  if v < 73692 then
    (if v < 73438 then
    (if v < 73392 then
    (if v < 73326 then
    (if v < 73325 then (.xor (.input ⟨1853,true⟩) (.input ⟨111,false⟩)) else (.bank (.xor (.input ⟨1853,true⟩) (.input ⟨14,false⟩)) (.neg (.input ⟨6,false⟩)) (.input ⟨195,false⟩))) else
    (if v < 73385 then (.conj (.xor (.input ⟨1854,true⟩) (.input ⟨1911,true⟩)) (.input ⟨1021,true⟩)) else (.side false 17 0 1 14))) else
    (if v < 73396 then
    (if v < 73395 then (.xor (.input ⟨1853,true⟩) (.input ⟨132,false⟩)) else (.bank (.input ⟨102,false⟩) (.neg (.xor (.input ⟨1853,true⟩) (.input ⟨104,false⟩))) (.input ⟨1006,true⟩))) else
    (if v < 73397 then (.conj (.xor (.input ⟨1860,true⟩) (.input ⟨1917,true⟩)) (.input ⟨1727,false⟩)) else (.conj (.xor (.input ⟨1860,true⟩) (.input ⟨1917,true⟩)) (.input ⟨1676,false⟩))))) else
    (if v < 73688 then
    (if v < 73440 then
    (if v < 73439 then (.side false 17 0 2 6) else (.xor (.input ⟨1848,true⟩) (.input ⟨77,false⟩))) else
    (if v < 73441 then (.bank (.xor (.input ⟨1848,true⟩) (.input ⟨14,false⟩)) (.neg (.input ⟨3,false⟩)) (.input ⟨168,false⟩)) else (.conj (.xor (.input ⟨1851,true⟩) (.input ⟨1863,true⟩)) (.input ⟨629,true⟩)))) else
    (if v < 73690 then
    (if v < 73689 then (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) else (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) else
    (if v < 73691 then (.xor (.input ⟨327,true⟩) (.input ⟨369,true⟩)) else (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)))))) else
    (if v < 73700 then
    (if v < 73696 then
    (if v < 73694 then
    (if v < 73693 then (.xor (.input ⟨318,true⟩) (.input ⟨32,false⟩)) else (.xor (.input ⟨318,true⟩) (.input ⟨369,false⟩))) else
    (if v < 73695 then (.xor (.input ⟨327,true⟩) (.input ⟨15,true⟩)) else (.xor (.input ⟨327,true⟩) (.input ⟨41,false⟩)))) else
    (if v < 73698 then
    (if v < 73697 then (.xor (.input ⟨318,false⟩) (.input ⟨327,false⟩)) else (.xor (.input ⟨369,true⟩) (.input ⟨32,false⟩))) else
    (if v < 73699 then (.xor (.input ⟨369,true⟩) (.input ⟨41,false⟩)) else (.xor (.input ⟨432,true⟩) (.input ⟨465,true⟩))))) else
    (if v < 73704 then
    (if v < 73702 then
    (if v < 73701 then (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) else (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) else
    (if v < 73703 then (.xor (.input ⟨422,true⟩) (.input ⟨465,false⟩)) else (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)))) else
    (if v < 73706 then
    (if v < 73705 then (.xor (.input ⟨432,true⟩) (.input ⟨54,false⟩)) else (.xor (.input ⟨422,false⟩) (.input ⟨432,false⟩))) else
    (if v < 73707 then (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩)) else (.xor (.input ⟨465,true⟩) (.input ⟨54,false⟩))))))

private def part9 (v : Nat) : E :=
  if v < 73724 then
    (if v < 73716 then
    (if v < 73712 then
    (if v < 73710 then
    (if v < 73709 then (.xor (.input ⟨537,true⟩) (.input ⟨570,true⟩)) else (.xor (.input ⟨527,true⟩) (.input ⟨17,true⟩))) else
    (if v < 73711 then (.xor (.input ⟨527,true⟩) (.input ⟨56,false⟩)) else (.xor (.input ⟨527,true⟩) (.input ⟨570,false⟩)))) else
    (if v < 73714 then
    (if v < 73713 then (.xor (.input ⟨537,true⟩) (.input ⟨17,true⟩)) else (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) else
    (if v < 73715 then (.xor (.input ⟨527,false⟩) (.input ⟨537,false⟩)) else (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩))))) else
    (if v < 73720 then
    (if v < 73718 then
    (if v < 73717 then (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩)) else (.xor (.input ⟨642,true⟩) (.input ⟨675,true⟩))) else
    (if v < 73719 then (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) else (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩)))) else
    (if v < 73722 then
    (if v < 73721 then (.xor (.input ⟨632,true⟩) (.input ⟨675,false⟩)) else (.xor (.input ⟨642,true⟩) (.input ⟨18,true⟩))) else
    (if v < 73723 then (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩)) else (.xor (.input ⟨632,false⟩) (.input ⟨642,false⟩)))))) else
    (if v < 73732 then
    (if v < 73728 then
    (if v < 73726 then
    (if v < 73725 then (.xor (.input ⟨675,true⟩) (.input ⟨67,false⟩)) else (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) else
    (if v < 73727 then (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) else (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩)))) else
    (if v < 73730 then
    (if v < 73729 then (.xor (.input ⟨929,true⟩) (.input ⟨979,true⟩)) else (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩))) else
    (if v < 73731 then (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩)) else (.xor (.input ⟨921,true⟩) (.input ⟨979,false⟩))))) else
    (if v < 73791 then
    (if v < 73735 then
    (if v < 73734 then (.xor (.input ⟨929,true⟩) (.input ⟨20,true⟩)) else (.xor (.input ⟨921,false⟩) (.input ⟨929,false⟩))) else
    (if v < 73736 then (.xor (.input ⟨979,true⟩) (.input ⟨88,true⟩)) else (.xor (.input ⟨979,true⟩) (.input ⟨104,false⟩)))) else
    (if v < 73794 then
    (if v < 73793 then (.xor (.input ⟨1664,true⟩) (.input ⟨1721,true⟩)) else (.xor (.input ⟨1657,true⟩) (.input ⟨95,true⟩))) else
    (if v < 73796 then (.xor (.input ⟨1657,true⟩) (.input ⟨1721,false⟩)) else
    (if v < 73800 then (.xor (.input ⟨1664,true⟩) (.input ⟨132,false⟩)) else (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)))))))

private def part10 (v : Nat) : E :=
  if v < 73829 then
    (if v < 73814 then
    (if v < 73809 then
    (if v < 73807 then
    (if v < 73806 then (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.input ⟨827,false⟩))) else
    (if v < 73808 then (.xor (.input ⟨136,false⟩) (.input ⟨145,false⟩)) else (.xor (.input ⟨406,false⟩) (.input ⟨409,false⟩)))) else
    (if v < 73812 then
    (if v < 73811 then (.conj (.xor (.input ⟨136,false⟩) (.input ⟨145,false⟩)) (.xor (.input ⟨406,false⟩) (.input ⟨409,false⟩))) else (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨422,true⟩))) (.input ⟨1,true⟩))) else
    (if v < 73813 then (.bank (.neg (.xor (.input ⟨432,true⟩) (.input ⟨54,false⟩))) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1849,true⟩)) else (.xor (.input ⟨406,false⟩) (.input ⟨419,false⟩))))) else
    (if v < 73824 then
    (if v < 73819 then
    (if v < 73816 then (.conj (.xor (.input ⟨136,false⟩) (.input ⟨145,false⟩)) (.xor (.input ⟨406,false⟩) (.input ⟨419,false⟩))) else (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨432,true⟩))) (.input ⟨1,true⟩))) else
    (if v < 73823 then (.xor (.input ⟨409,false⟩) (.input ⟨419,false⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.neg (.xor (.input ⟨527,true⟩) (.input ⟨56,false⟩))) (.input ⟨828,false⟩)))) else
    (if v < 73826 then
    (if v < 73825 then (.xor (.input ⟨148,false⟩) (.input ⟨157,false⟩)) else (.xor (.input ⟨511,false⟩) (.input ⟨514,false⟩))) else
    (if v < 73828 then (.conj (.xor (.input ⟨148,false⟩) (.input ⟨157,false⟩)) (.xor (.input ⟨511,false⟩) (.input ⟨514,false⟩))) else (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨527,true⟩))) (.input ⟨2,true⟩)))))) else
    (if v < 73843 then
    (if v < 73833 then
    (if v < 73831 then
    (if v < 73830 then (.bank (.neg (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1850,true⟩)) else (.xor (.input ⟨511,false⟩) (.input ⟨524,false⟩))) else
    (if v < 73832 then (.conj (.xor (.input ⟨148,false⟩) (.input ⟨157,false⟩)) (.xor (.input ⟨511,false⟩) (.input ⟨524,false⟩))) else (.xor (.input ⟨187,true⟩) (.input ⟨537,true⟩)))) else
    (if v < 73841 then
    (if v < 73840 then (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨537,true⟩))) (.input ⟨2,true⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨829,false⟩))) else
    (if v < 73842 then (.xor (.input ⟨159,false⟩) (.input ⟨168,false⟩)) else (.xor (.input ⟨616,false⟩) (.input ⟨619,false⟩))))) else
    (if v < 73847 then
    (if v < 73845 then
    (if v < 73844 then (.conj (.xor (.input ⟨159,false⟩) (.input ⟨168,false⟩)) (.xor (.input ⟨616,false⟩) (.input ⟨619,false⟩))) else (.xor (.input ⟨187,true⟩) (.input ⟨632,true⟩))) else
    (if v < 73846 then (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨632,true⟩))) (.input ⟨3,true⟩)) else (.bank (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1851,true⟩)))) else
    (if v < 73850 then
    (if v < 73848 then (.xor (.input ⟨616,false⟩) (.input ⟨629,false⟩)) else (.conj (.xor (.input ⟨159,false⟩) (.input ⟨168,false⟩)) (.xor (.input ⟨616,false⟩) (.input ⟨629,false⟩)))) else
    (if v < 73851 then (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨642,true⟩))) (.input ⟨3,true⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.xor (.input ⟨675,true⟩) (.input ⟨67,false⟩)) (.input ⟨829,false⟩))))))

private def part11 (v : Nat) : E :=
  if v < 74011 then
    (if v < 73992 then
    (if v < 73858 then
    (if v < 73854 then
    (if v < 73853 then (.bank (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1851,true⟩)) else (.xor (.input ⟨619,false⟩) (.input ⟨629,false⟩))) else
    (if v < 73856 then (.conj (.xor (.input ⟨159,false⟩) (.input ⟨168,false⟩)) (.xor (.input ⟨619,false⟩) (.input ⟨629,false⟩))) else (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨675,true⟩))) (.input ⟨3,true⟩)))) else
    (if v < 73975 then
    (if v < 73859 then (.xor (.input ⟨169,false⟩) (.input ⟨178,false⟩)) else (.xor (.input ⟨721,false⟩) (.input ⟨734,false⟩))) else
    (if v < 73981 then (.xor (.input ⟨185,true⟩) (.input ⟨222,false⟩)) else (.xor (.input ⟨1638,false⟩) (.input ⟨1651,false⟩))))) else
    (if v < 74007 then
    (if v < 73997 then
    (if v < 73993 then (.xor (.input ⟨186,true⟩) (.input ⟨223,false⟩)) else (.xor (.input ⟨1743,false⟩) (.input ⟨1749,false⟩))) else
    (if v < 73998 then (.conj (.xor (.input ⟨186,true⟩) (.input ⟨223,false⟩)) (.input ⟨1743,false⟩)) else (.xor (.input ⟨187,true⟩) (.input ⟨13,true⟩)))) else
    (if v < 74009 then
    (if v < 74008 then (.conj (.input ⟨136,false⟩) (.xor (.input ⟨406,false⟩) (.input ⟨419,false⟩))) else (.xor (.input ⟨432,true⟩) (.input ⟨1,true⟩))) else
    (if v < 74010 then (.bank (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨827,true⟩)) else (.conj (.input ⟨136,false⟩) (.xor (.input ⟨409,false⟩) (.input ⟨419,false⟩))))))) else
    (if v < 74031 then
    (if v < 74024 then
    (if v < 74016 then
    (if v < 74015 then (.xor (.input ⟨465,true⟩) (.input ⟨1,true⟩)) else (.conj (.input ⟨148,false⟩) (.xor (.input ⟨511,false⟩) (.input ⟨524,false⟩)))) else
    (if v < 74023 then (.xor (.input ⟨537,true⟩) (.input ⟨2,true⟩)) else (.conj (.input ⟨159,false⟩) (.xor (.input ⟨616,false⟩) (.input ⟨629,false⟩))))) else
    (if v < 74026 then
    (if v < 74025 then (.xor (.input ⟨642,true⟩) (.input ⟨3,true⟩)) else (.bank (.xor (.input ⟨675,true⟩) (.input ⟨67,false⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨829,true⟩))) else
    (if v < 74027 then (.conj (.input ⟨159,false⟩) (.xor (.input ⟨619,false⟩) (.input ⟨629,false⟩))) else (.xor (.input ⟨675,true⟩) (.input ⟨3,true⟩))))) else
    (if v < 74098 then
    (if v < 74096 then
    (if v < 74093 then (.conj (.input ⟨169,false⟩) (.input ⟨734,false⟩)) else (.conj (.input ⟨186,true⟩) (.input ⟨1743,false⟩))) else
    (if v < 74097 then (.bank (.neg (.xor (.input ⟨327,true⟩) (.input ⟨41,false⟩))) (.neg (.input ⟨14,false⟩)) (.input ⟨1848,true⟩)) else (.bank (.neg (.xor (.input ⟨369,true⟩) (.input ⟨41,false⟩))) (.neg (.input ⟨14,false⟩)) (.input ⟨1848,true⟩)))) else
    (if v < 74125 then
    (if v < 74099 then (.conj (.input ⟨145,false⟩) (.xor (.input ⟨406,false⟩) (.input ⟨409,false⟩))) else (.xor (.input ⟨422,true⟩) (.input ⟨1,true⟩))) else
    (if v < 74189 then (.conj (.input ⟨178,false⟩) (.input ⟨721,false⟩)) else
    (if v < 74192 then (.conj (.input ⟨223,false⟩) (.input ⟨1749,false⟩)) else (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.input ⟨224,false⟩)))))))

private def part12 (v : Nat) : E :=
  if v < 74228 then
    (if v < 74216 then
    (if v < 74212 then
    (if v < 74207 then
    (if v < 74202 then (.xor (.input ⟨315,true⟩) (.input ⟨330,false⟩)) else (.xor (.input ⟨525,true⟩) (.input ⟨549,false⟩))) else
    (if v < 74211 then (.xor (.input ⟨539,false⟩) (.input ⟨549,false⟩)) else (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.input ⟨226,false⟩)))) else
    (if v < 74214 then
    (if v < 74213 then (.bank (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.neg (.xor (.input ⟨318,true⟩) (.input ⟨32,false⟩))) (.input ⟨841,true⟩)) else (.xor (.input ⟨316,true⟩) (.input ⟨341,false⟩))) else
    (if v < 74215 then (.xor (.input ⟨630,true⟩) (.input ⟨644,false⟩)) else (.conj (.xor (.input ⟨316,true⟩) (.input ⟨341,false⟩)) (.xor (.input ⟨630,true⟩) (.input ⟨644,false⟩)))))) else
    (if v < 74220 then
    (if v < 74218 then
    (if v < 74217 then (.xor (.input ⟨318,true⟩) (.input ⟨632,true⟩)) else (.xor (.neg (.xor (.input ⟨318,true⟩) (.input ⟨632,true⟩))) (.input ⟨30,true⟩))) else
    (if v < 74219 then (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.xor (.input ⟨642,true⟩) (.input ⟨18,true⟩)) (.input ⟨226,false⟩)) else (.xor (.input ⟨630,true⟩) (.input ⟨654,false⟩)))) else
    (if v < 74222 then
    (if v < 74221 then (.conj (.xor (.input ⟨316,true⟩) (.input ⟨341,false⟩)) (.xor (.input ⟨630,true⟩) (.input ⟨654,false⟩))) else (.xor (.input ⟨318,true⟩) (.input ⟨642,true⟩))) else
    (if v < 74224 then (.xor (.neg (.xor (.input ⟨318,true⟩) (.input ⟨642,true⟩))) (.input ⟨30,true⟩)) else (.xor (.input ⟨644,false⟩) (.input ⟨654,false⟩)))))) else
    (if v < 74362 then
    (if v < 74232 then
    (if v < 74230 then
    (if v < 74229 then (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.input ⟨227,false⟩)) else (.xor (.input ⟨317,true⟩) (.input ⟨351,false⟩))) else
    (if v < 74231 then (.xor (.input ⟨735,true⟩) (.input ⟨759,false⟩)) else (.conj (.xor (.input ⟨317,true⟩) (.input ⟨351,false⟩)) (.xor (.input ⟨735,true⟩) (.input ⟨759,false⟩))))) else
    (if v < 74237 then
    (if v < 74233 then (.xor (.input ⟨318,true⟩) (.input ⟨747,true⟩)) else (.xor (.neg (.xor (.input ⟨318,true⟩) (.input ⟨747,true⟩))) (.input ⟨31,true⟩))) else
    (if v < 74238 then (.conj (.xor (.input ⟨317,true⟩) (.input ⟨351,false⟩)) (.input ⟨759,false⟩)) else (.xor (.input ⟨318,true⟩) (.input ⟨31,true⟩))))) else
    (if v < 74366 then
    (if v < 74364 then
    (if v < 74363 then (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨236,false⟩)) else (.bank (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.neg (.xor (.input ⟨318,true⟩) (.input ⟨32,false⟩))) (.input ⟨850,true⟩))) else
    (if v < 74365 then (.xor (.input ⟨326,true⟩) (.input ⟨368,true⟩)) else (.xor (.input ⟨1757,true⟩) (.input ⟨1774,false⟩)))) else
    (if v < 74369 then
    (if v < 74368 then (.conj (.xor (.input ⟨326,true⟩) (.input ⟨368,true⟩)) (.xor (.input ⟨1757,true⟩) (.input ⟨1774,false⟩))) else (.xor (.neg (.xor (.input ⟨318,true⟩) (.input ⟨1762,true⟩))) (.input ⟨40,true⟩))) else
    (if v < 74370 then (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.neg (.input ⟨28,true⟩)) (.input ⟨236,false⟩)) else (.conj (.xor (.input ⟨326,true⟩) (.input ⟨368,true⟩)) (.input ⟨1757,true⟩))))))

private def part13 (v : Nat) : E :=
  if v < 74531 then
    (if v < 74391 then
    (if v < 74382 then
    (if v < 74380 then
    (if v < 74379 then (.xor (.input ⟨318,true⟩) (.input ⟨40,true⟩)) else (.bank (.xor (.input ⟨327,true⟩) (.input ⟨15,true⟩)) (.xor (.input ⟨527,true⟩) (.input ⟨17,true⟩)) (.input ⟨225,false⟩))) else
    (if v < 74381 then (.xor (.input ⟨315,true⟩) (.input ⟨339,false⟩)) else (.conj (.xor (.input ⟨315,true⟩) (.input ⟨339,false⟩)) (.xor (.input ⟨525,true⟩) (.input ⟨539,false⟩))))) else
    (if v < 74389 then
    (if v < 74383 then (.xor (.input ⟨327,true⟩) (.input ⟨527,true⟩)) else (.xor (.neg (.xor (.input ⟨327,true⟩) (.input ⟨527,true⟩))) (.input ⟨29,true⟩))) else
    (if v < 74390 then (.bank (.neg (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩))) (.neg (.xor (.input ⟨327,true⟩) (.input ⟨41,false⟩))) (.input ⟨1862,true⟩)) else (.conj (.xor (.input ⟨315,true⟩) (.input ⟨339,false⟩)) (.xor (.input ⟨539,false⟩) (.input ⟨549,false⟩)))))) else
    (if v < 74404 then
    (if v < 74394 then
    (if v < 74392 then (.xor (.input ⟨327,true⟩) (.input ⟨570,true⟩)) else (.xor (.neg (.xor (.input ⟨327,true⟩) (.input ⟨570,true⟩))) (.input ⟨29,true⟩))) else
    (if v < 74403 then (.xor (.input ⟨316,true⟩) (.input ⟨350,false⟩)) else (.bank (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.neg (.xor (.input ⟨327,true⟩) (.input ⟨41,false⟩))) (.input ⟨1863,true⟩)))) else
    (if v < 74406 then
    (if v < 74405 then (.conj (.xor (.input ⟨316,true⟩) (.input ⟨350,false⟩)) (.xor (.input ⟨644,false⟩) (.input ⟨654,false⟩))) else (.xor (.input ⟨327,true⟩) (.input ⟨675,true⟩))) else
    (if v < 74409 then (.xor (.neg (.xor (.input ⟨327,true⟩) (.input ⟨675,true⟩))) (.input ⟨30,true⟩)) else (.xor (.input ⟨317,true⟩) (.input ⟨360,false⟩)))))) else
    (if v < 74559 then
    (if v < 74551 then
    (if v < 74549 then
    (if v < 74536 then (.bank (.xor (.input ⟨369,true⟩) (.input ⟨32,false⟩)) (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.input ⟨839,false⟩)) else (.xor (.input ⟨330,false⟩) (.input ⟨339,false⟩))) else
    (if v < 74550 then (.bank (.xor (.input ⟨369,true⟩) (.input ⟨32,false⟩)) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨841,false⟩)) else (.xor (.input ⟨341,false⟩) (.input ⟨350,false⟩)))) else
    (if v < 74553 then
    (if v < 74552 then (.conj (.xor (.input ⟨341,false⟩) (.input ⟨350,false⟩)) (.xor (.input ⟨630,true⟩) (.input ⟨644,false⟩))) else (.xor (.input ⟨369,true⟩) (.input ⟨632,true⟩))) else
    (if v < 74558 then (.xor (.neg (.xor (.input ⟨369,true⟩) (.input ⟨632,true⟩))) (.input ⟨30,true⟩)) else (.bank (.xor (.input ⟨369,true⟩) (.input ⟨32,false⟩)) (.xor (.input ⟨675,true⟩) (.input ⟨67,false⟩)) (.input ⟨841,false⟩))))) else
    (if v < 74568 then
    (if v < 74562 then
    (if v < 74560 then (.bank (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.neg (.xor (.input ⟨369,true⟩) (.input ⟨41,false⟩))) (.input ⟨1863,true⟩)) else (.conj (.xor (.input ⟨341,false⟩) (.input ⟨350,false⟩)) (.xor (.input ⟨644,false⟩) (.input ⟨654,false⟩)))) else
    (if v < 74564 then (.xor (.neg (.xor (.input ⟨369,true⟩) (.input ⟨675,true⟩))) (.input ⟨30,true⟩)) else (.xor (.input ⟨351,false⟩) (.input ⟨360,false⟩)))) else
    (if v < 74675 then
    (if v < 74569 then (.conj (.xor (.input ⟨351,false⟩) (.input ⟨360,false⟩)) (.input ⟨735,true⟩)) else (.xor (.input ⟨369,true⟩) (.input ⟨31,true⟩))) else
    (if v < 74676 then (.bank (.xor (.input ⟨369,true⟩) (.input ⟨32,false⟩)) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨850,false⟩)) else
    (if v < 74677 then (.xor (.input ⟨368,true⟩) (.input ⟨405,false⟩)) else (.conj (.xor (.input ⟨368,true⟩) (.input ⟨405,false⟩)) (.xor (.input ⟨1757,true⟩) (.input ⟨1774,false⟩))))))))

private def part14 (v : Nat) : E :=
  if v < 74853 then
    (if v < 74695 then
    (if v < 74689 then
    (if v < 74687 then
    (if v < 74679 then (.xor (.input ⟨369,true⟩) (.input ⟨1762,true⟩)) else (.xor (.neg (.xor (.input ⟨369,true⟩) (.input ⟨1762,true⟩))) (.input ⟨40,true⟩))) else
    (if v < 74688 then (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨537,true⟩) (.input ⟨17,true⟩)) (.input ⟨237,false⟩)) else (.bank (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.input ⟨851,true⟩)))) else
    (if v < 74693 then
    (if v < 74690 then (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.input ⟨238,false⟩)) else (.bank (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.input ⟨852,true⟩))) else
    (if v < 74694 then (.conj (.xor (.input ⟨420,true⟩) (.input ⟨434,false⟩)) (.xor (.input ⟨631,true⟩) (.input ⟨655,false⟩))) else (.xor (.input ⟨422,true⟩) (.input ⟨632,true⟩))))) else
    (if v < 74699 then
    (if v < 74697 then
    (if v < 74696 then (.xor (.neg (.xor (.input ⟨422,true⟩) (.input ⟨632,true⟩))) (.input ⟨42,true⟩)) else (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨642,true⟩) (.input ⟨18,true⟩)) (.input ⟨238,false⟩))) else
    (if v < 74698 then (.xor (.input ⟨631,true⟩) (.input ⟨665,false⟩)) else (.conj (.xor (.input ⟨420,true⟩) (.input ⟨434,false⟩)) (.xor (.input ⟨631,true⟩) (.input ⟨665,false⟩))))) else
    (if v < 74702 then
    (if v < 74700 then (.xor (.input ⟨422,true⟩) (.input ⟨642,true⟩)) else (.xor (.neg (.xor (.input ⟨422,true⟩) (.input ⟨642,true⟩))) (.input ⟨42,true⟩))) else
    (if v < 74708 then (.xor (.input ⟨655,false⟩) (.input ⟨665,false⟩)) else (.xor (.input ⟨736,true⟩) (.input ⟨770,false⟩)))))) else
    (if v < 74862 then
    (if v < 74857 then
    (if v < 74855 then
    (if v < 74854 then (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨248,false⟩)) else (.bank (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.input ⟨861,true⟩))) else
    (if v < 74856 then (.xor (.input ⟨431,true⟩) (.input ⟨464,true⟩)) else (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩)))) else
    (if v < 74860 then
    (if v < 74859 then (.conj (.xor (.input ⟨431,true⟩) (.input ⟨464,true⟩)) (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩))) else (.xor (.neg (.xor (.input ⟨422,true⟩) (.input ⟨1762,true⟩))) (.input ⟨53,true⟩))) else
    (if v < 74861 then (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.neg (.input ⟨28,true⟩)) (.input ⟨248,false⟩)) else (.conj (.xor (.input ⟨431,true⟩) (.input ⟨464,true⟩)) (.input ⟨1758,true⟩))))) else
    (if v < 74873 then
    (if v < 74871 then
    (if v < 74870 then (.xor (.input ⟨422,true⟩) (.input ⟨53,true⟩)) else (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.input ⟨238,false⟩))) else
    (if v < 74872 then (.xor (.input ⟨420,true⟩) (.input ⟨444,false⟩)) else (.conj (.xor (.input ⟨420,true⟩) (.input ⟨444,false⟩)) (.xor (.input ⟨631,true⟩) (.input ⟨655,false⟩))))) else
    (if v < 74880 then
    (if v < 74874 then (.xor (.input ⟨432,true⟩) (.input ⟨632,true⟩)) else (.xor (.neg (.xor (.input ⟨432,true⟩) (.input ⟨632,true⟩))) (.input ⟨42,true⟩))) else
    (if v < 74881 then (.bank (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.neg (.xor (.input ⟨432,true⟩) (.input ⟨54,false⟩))) (.input ⟨1874,true⟩)) else (.conj (.xor (.input ⟨420,true⟩) (.input ⟨444,false⟩)) (.xor (.input ⟨655,false⟩) (.input ⟨665,false⟩)))))))

private def part15 (v : Nat) : E :=
  if v < 75024 then
    (if v < 74891 then
    (if v < 74886 then
    (if v < 74884 then
    (if v < 74883 then (.xor (.input ⟨432,true⟩) (.input ⟨675,true⟩)) else (.xor (.neg (.xor (.input ⟨432,true⟩) (.input ⟨675,true⟩))) (.input ⟨42,true⟩))) else
    (if v < 74885 then (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.input ⟨239,false⟩)) else (.bank (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.neg (.xor (.input ⟨432,true⟩) (.input ⟨54,false⟩))) (.input ⟨1875,true⟩)))) else
    (if v < 74889 then
    (if v < 74887 then (.xor (.input ⟨421,true⟩) (.input ⟨455,false⟩)) else (.conj (.xor (.input ⟨421,true⟩) (.input ⟨455,false⟩)) (.xor (.input ⟨736,true⟩) (.input ⟨770,false⟩)))) else
    (if v < 74890 then (.xor (.neg (.xor (.input ⟨432,true⟩) (.input ⟨747,true⟩))) (.input ⟨43,true⟩)) else (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.neg (.input ⟨19,true⟩)) (.input ⟨239,false⟩))))) else
    (if v < 75010 then
    (if v < 75008 then
    (if v < 74892 then (.conj (.xor (.input ⟨421,true⟩) (.input ⟨455,false⟩)) (.input ⟨736,true⟩)) else (.xor (.input ⟨432,true⟩) (.input ⟨43,true⟩))) else
    (if v < 75009 then (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨248,false⟩)) else (.xor (.input ⟨431,true⟩) (.input ⟨510,false⟩)))) else
    (if v < 75022 then
    (if v < 75012 then (.conj (.xor (.input ⟨431,true⟩) (.input ⟨510,false⟩)) (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩))) else (.xor (.neg (.xor (.input ⟨432,true⟩) (.input ⟨1762,true⟩))) (.input ⟨53,true⟩))) else
    (if v < 75023 then (.bank (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩)) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨852,false⟩)) else (.xor (.input ⟨434,false⟩) (.input ⟨444,false⟩)))))) else
    (if v < 75042 then
    (if v < 75037 then
    (if v < 75026 then
    (if v < 75025 then (.conj (.xor (.input ⟨434,false⟩) (.input ⟨444,false⟩)) (.xor (.input ⟨631,true⟩) (.input ⟨655,false⟩))) else (.xor (.input ⟨465,true⟩) (.input ⟨632,true⟩))) else
    (if v < 75036 then (.xor (.neg (.xor (.input ⟨465,true⟩) (.input ⟨632,true⟩))) (.input ⟨42,true⟩)) else (.bank (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.neg (.xor (.input ⟨465,true⟩) (.input ⟨54,false⟩))) (.input ⟨1875,true⟩)))) else
    (if v < 75040 then
    (if v < 75038 then (.xor (.input ⟨445,false⟩) (.input ⟨455,false⟩)) else (.conj (.xor (.input ⟨445,false⟩) (.input ⟨455,false⟩)) (.xor (.input ⟨736,true⟩) (.input ⟨770,false⟩)))) else
    (if v < 75041 then (.xor (.neg (.xor (.input ⟨465,true⟩) (.input ⟨747,true⟩))) (.input ⟨43,true⟩)) else (.conj (.xor (.input ⟨445,false⟩) (.input ⟨455,false⟩)) (.input ⟨736,true⟩))))) else
    (if v < 75161 then
    (if v < 75159 then
    (if v < 75158 then (.xor (.input ⟨465,true⟩) (.input ⟨43,true⟩)) else (.bank (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩)) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨861,false⟩))) else
    (if v < 75160 then (.xor (.input ⟨464,true⟩) (.input ⟨510,false⟩)) else (.conj (.xor (.input ⟨464,true⟩) (.input ⟨510,false⟩)) (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩))))) else
    (if v < 75163 then
    (if v < 75162 then (.xor (.input ⟨465,true⟩) (.input ⟨1762,true⟩)) else (.xor (.neg (.xor (.input ⟨465,true⟩) (.input ⟨1762,true⟩))) (.input ⟨53,true⟩))) else
    (if v < 75164 then (.conj (.xor (.input ⟨464,true⟩) (.input ⟨510,false⟩)) (.input ⟨1758,true⟩)) else
    (if v < 75170 then (.xor (.input ⟨465,true⟩) (.input ⟨53,true⟩)) else (.bank (.xor (.input ⟨527,true⟩) (.input ⟨17,true⟩)) (.xor (.input ⟨642,true⟩) (.input ⟨18,true⟩)) (.input ⟨249,false⟩)))))))

private def part16 (v : Nat) : E :=
  if v < 75475 then
    (if v < 75325 then
    (if v < 75320 then
    (if v < 75305 then
    (if v < 75174 then (.bank (.xor (.input ⟨675,true⟩) (.input ⟨67,false⟩)) (.neg (.xor (.input ⟨527,true⟩) (.input ⟨56,false⟩))) (.input ⟨862,true⟩)) else (.xor (.input ⟨737,true⟩) (.input ⟨780,false⟩))) else
    (if v < 75319 then (.xor (.input ⟨1654,true⟩) (.input ⟨1690,false⟩)) else (.bank (.xor (.input ⟨527,true⟩) (.input ⟨17,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨259,false⟩)))) else
    (if v < 75322 then
    (if v < 75321 then (.bank (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.neg (.xor (.input ⟨527,true⟩) (.input ⟨56,false⟩))) (.input ⟨871,true⟩)) else (.xor (.input ⟨536,true⟩) (.input ⟨569,true⟩))) else
    (if v < 75323 then (.xor (.input ⟨1759,true⟩) (.input ⟨1795,false⟩)) else (.conj (.xor (.input ⟨536,true⟩) (.input ⟨569,true⟩)) (.xor (.input ⟨1759,true⟩) (.input ⟨1795,false⟩)))))) else
    (if v < 75338 then
    (if v < 75334 then
    (if v < 75333 then (.xor (.neg (.xor (.input ⟨527,true⟩) (.input ⟨1762,true⟩))) (.input ⟨65,true⟩)) else (.bank (.xor (.input ⟨537,true⟩) (.input ⟨17,true⟩)) (.xor (.input ⟨642,true⟩) (.input ⟨18,true⟩)) (.input ⟨249,false⟩))) else
    (if v < 75335 then (.bank (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.neg (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) (.input ⟨1884,true⟩)) else (.bank (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.neg (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) (.input ⟨1884,true⟩)))) else
    (if v < 75472 then
    (if v < 75470 then (.xor (.input ⟨526,true⟩) (.input ⟨560,false⟩)) else (.bank (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨862,false⟩))) else
    (if v < 75473 then (.bank (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) (.xor (.input ⟨675,true⟩) (.input ⟨67,false⟩)) (.input ⟨862,false⟩)) else (.bank (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.neg (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩))) (.input ⟨1884,true⟩)))))) else
    (if v < 75608 then
    (if v < 75597 then
    (if v < 75480 then
    (if v < 75479 then (.xor (.input ⟨550,false⟩) (.input ⟨560,false⟩)) else (.conj (.xor (.input ⟨550,false⟩) (.input ⟨560,false⟩)) (.input ⟨737,true⟩))) else
    (if v < 75596 then (.xor (.input ⟨570,true⟩) (.input ⟨55,true⟩)) else (.bank (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨871,false⟩)))) else
    (if v < 75599 then
    (if v < 75598 then (.xor (.input ⟨569,true⟩) (.input ⟨615,false⟩)) else (.conj (.xor (.input ⟨569,true⟩) (.input ⟨615,false⟩)) (.xor (.input ⟨1759,true⟩) (.input ⟨1795,false⟩)))) else
    (if v < 75600 then (.xor (.input ⟨570,true⟩) (.input ⟨1762,true⟩)) else (.xor (.neg (.xor (.input ⟨570,true⟩) (.input ⟨1762,true⟩))) (.input ⟨65,true⟩))))) else
    (if v < 75612 then
    (if v < 75610 then
    (if v < 75609 then (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.input ⟨261,false⟩)) else (.bank (.neg (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩))) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨872,true⟩))) else
    (if v < 75611 then (.xor (.input ⟨633,true⟩) (.input ⟨666,true⟩)) else (.xor (.input ⟨919,true⟩) (.input ⟨954,false⟩)))) else
    (if v < 75620 then
    (if v < 75614 then (.conj (.xor (.input ⟨633,true⟩) (.input ⟨666,true⟩)) (.xor (.input ⟨919,true⟩) (.input ⟨954,false⟩))) else (.xor (.neg (.xor (.input ⟨632,true⟩) (.input ⟨921,true⟩))) (.input ⟨68,true⟩))) else
    (if v < 75621 then (.bank (.xor (.input ⟨979,true⟩) (.input ⟨88,true⟩)) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨872,true⟩)) else (.xor (.input ⟨954,false⟩) (.input ⟨962,false⟩))))))

private def part17 (v : Nat) : E :=
  if v < 76145 then
    (if v < 75762 then
    (if v < 75746 then
    (if v < 75624 then
    (if v < 75623 then (.conj (.xor (.input ⟨633,true⟩) (.input ⟨666,true⟩)) (.xor (.input ⟨954,false⟩) (.input ⟨962,false⟩))) else (.xor (.input ⟨632,true⟩) (.input ⟨979,true⟩))) else
    (if v < 75730 then (.xor (.neg (.xor (.input ⟨632,true⟩) (.input ⟨979,true⟩))) (.input ⟨68,true⟩)) else (.xor (.input ⟨1655,true⟩) (.input ⟨1699,false⟩)))) else
    (if v < 75760 then
    (if v < 75747 then (.xor (.input ⟨641,true⟩) (.input ⟨674,true⟩)) else (.xor (.input ⟨1760,true⟩) (.input ⟨1804,false⟩))) else
    (if v < 75761 then (.bank (.neg (.input ⟨87,false⟩)) (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.input ⟨1894,true⟩)) else (.bank (.xor (.input ⟨642,true⟩) (.input ⟨18,true⟩)) (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.input ⟨261,false⟩))))) else
    (if v < 75860 then
    (if v < 75764 then
    (if v < 75763 then (.xor (.input ⟨633,true⟩) (.input ⟨684,false⟩)) else (.conj (.xor (.input ⟨633,true⟩) (.input ⟨684,false⟩)) (.xor (.input ⟨919,true⟩) (.input ⟨954,false⟩)))) else
    (if v < 75765 then (.xor (.input ⟨642,true⟩) (.input ⟨921,true⟩)) else (.xor (.neg (.xor (.input ⟨642,true⟩) (.input ⟨921,true⟩))) (.input ⟨68,true⟩)))) else
    (if v < 75883 then
    (if v < 75874 then (.xor (.input ⟨640,true⟩) (.input ⟨719,false⟩)) else (.xor (.input ⟨641,true⟩) (.input ⟨720,false⟩))) else
    (if v < 76009 then (.bank (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.input ⟨1894,true⟩)) else (.xor (.input ⟨920,true⟩) (.input ⟨963,false⟩)))))) else
    (if v < 76400 then
    (if v < 76290 then
    (if v < 76150 then
    (if v < 76149 then (.xor (.input ⟨1761,true⟩) (.input ⟨1812,false⟩)) else (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.neg (.input ⟨28,true⟩)) (.input ⟨278,false⟩))) else
    (if v < 76151 then (.conj (.xor (.input ⟨746,true⟩) (.input ⟨825,false⟩)) (.input ⟨1761,true⟩)) else (.xor (.input ⟨747,true⟩) (.input ⟨86,true⟩)))) else
    (if v < 76398 then
    (if v < 76383 then (.conj (.input ⟨825,false⟩) (.input ⟨1761,true⟩)) else (.xor (.input ⟨927,true⟩) (.input ⟨977,true⟩))) else
    (if v < 76399 then (.bank (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨286,false⟩)) else (.bank (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.neg (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩))) (.input ⟨888,true⟩))))) else
    (if v < 76604 then
    (if v < 76402 then
    (if v < 76401 then (.xor (.input ⟨928,true⟩) (.input ⟨978,true⟩)) else (.xor (.input ⟨1763,true⟩) (.input ⟨1820,true⟩))) else
    (if v < 76404 then (.conj (.xor (.input ⟨928,true⟩) (.input ⟨978,true⟩)) (.xor (.input ⟨1763,true⟩) (.input ⟨1820,true⟩))) else (.xor (.neg (.xor (.input ⟨921,true⟩) (.input ⟨1762,true⟩))) (.input ⟨103,true⟩)))) else
    (if v < 76606 then
    (if v < 76605 then (.bank (.xor (.input ⟨979,true⟩) (.input ⟨88,true⟩)) (.neg (.input ⟨96,true⟩)) (.input ⟨888,false⟩)) else (.conj (.xor (.input ⟨978,true⟩) (.input ⟨1007,false⟩)) (.input ⟨1820,true⟩))) else
    (if v < 77560 then (.xor (.input ⟨979,true⟩) (.input ⟨103,true⟩)) else
    (if v < 77561 then (.side true 0 1 2 0) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.input ⟨32,false⟩) (.input ⟨826,false⟩)))))))

private def part18 (v : Nat) : E :=
  if v < 77586 then
    (if v < 77574 then
    (if v < 77566 then
    (if v < 77564 then
    (if v < 77563 then (.bank (.input ⟨41,false⟩) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1848,true⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.input ⟨88,true⟩) (.input ⟨830,false⟩))) else
    (if v < 77565 then (.bank (.input ⟨104,false⟩) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1853,true⟩)) else (.side true 0 1 2 3))) else
    (if v < 77572 then
    (if v < 77568 then (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.neg (.input ⟨32,false⟩)) (.input ⟨826,false⟩)) else (.xor (.input ⟨187,true⟩) (.input ⟨1,true⟩))) else
    (if v < 77573 then (.bank (.input ⟨54,false⟩) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1849,true⟩)) else (.conj (.xor (.input ⟨136,false⟩) (.input ⟨145,false⟩)) (.input ⟨419,true⟩))))) else
    (if v < 77578 then
    (if v < 77576 then
    (if v < 77575 then (.side true 0 1 2 4) else (.xor (.input ⟨187,true⟩) (.input ⟨1,true⟩))) else
    (if v < 77577 then (.conj (.xor (.input ⟨136,false⟩) (.input ⟨145,false⟩)) (.input ⟨406,false⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.neg (.input ⟨44,false⟩)) (.input ⟨827,false⟩)))) else
    (if v < 77582 then
    (if v < 77581 then (.conj (.xor (.input ⟨136,false⟩) (.input ⟨145,false⟩)) (.input ⟨409,false⟩)) else (.xor (.input ⟨187,true⟩) (.input ⟨2,true⟩))) else
    (if v < 77585 then (.conj (.xor (.input ⟨148,false⟩) (.input ⟨157,false⟩)) (.input ⟨511,true⟩)) else (.bank (.input ⟨66,false⟩) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1850,true⟩)))))) else
    (if v < 77594 then
    (if v < 77590 then
    (if v < 77588 then
    (if v < 77587 then (.conj (.xor (.input ⟨148,false⟩) (.input ⟨157,false⟩)) (.input ⟨524,true⟩)) else (.side true 0 1 2 5)) else
    (if v < 77589 then (.xor (.input ⟨187,true⟩) (.input ⟨2,true⟩)) else (.conj (.xor (.input ⟨148,false⟩) (.input ⟨157,false⟩)) (.input ⟨511,false⟩)))) else
    (if v < 77592 then
    (if v < 77591 then (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.neg (.input ⟨56,false⟩)) (.input ⟨828,false⟩)) else (.conj (.xor (.input ⟨148,false⟩) (.input ⟨157,false⟩)) (.input ⟨514,false⟩))) else
    (if v < 77593 then (.bank (.neg (.input ⟨66,false⟩)) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1850,true⟩)) else (.conj (.xor (.input ⟨148,false⟩) (.input ⟨157,false⟩)) (.input ⟨524,false⟩))))) else
    (if v < 77601 then
    (if v < 77597 then
    (if v < 77596 then (.xor (.input ⟨187,true⟩) (.input ⟨3,true⟩)) else (.bank (.xor (.input ⟨187,true⟩) (.input ⟨5,false⟩)) (.input ⟨67,false⟩) (.input ⟨829,false⟩))) else
    (if v < 77600 then (.conj (.xor (.input ⟨159,false⟩) (.input ⟨168,false⟩)) (.input ⟨619,true⟩)) else (.side true 0 1 2 6))) else
    (if v < 77605 then
    (if v < 77602 then (.xor (.input ⟨187,true⟩) (.input ⟨3,true⟩)) else (.conj (.xor (.input ⟨159,false⟩) (.input ⟨168,false⟩)) (.input ⟨616,false⟩))) else
    (if v < 77606 then (.bank (.neg (.input ⟨77,false⟩)) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1851,true⟩)) else (.conj (.xor (.input ⟨159,false⟩) (.input ⟨168,false⟩)) (.input ⟨629,false⟩))))))

private def part19 (v : Nat) : E :=
  if v < 77723 then
    (if v < 77698 then
    (if v < 77685 then
    (if v < 77609 then
    (if v < 77608 then (.xor (.input ⟨187,true⟩) (.input ⟨4,true⟩)) else (.conj (.xor (.input ⟨169,false⟩) (.input ⟨178,false⟩)) (.input ⟨721,true⟩))) else
    (if v < 77610 then (.bank (.input ⟨87,false⟩) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1852,true⟩)) else (.conj (.xor (.input ⟨169,false⟩) (.input ⟨178,false⟩)) (.input ⟨734,true⟩)))) else
    (if v < 77696 then
    (if v < 77692 then (.side true 0 1 2 14) else (.xor (.input ⟨187,true⟩) (.input ⟨12,true⟩))) else
    (if v < 77697 then (.bank (.input ⟨132,false⟩) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1860,true⟩)) else (.conj (.xor (.input ⟨185,true⟩) (.input ⟨222,false⟩)) (.input ⟨1651,true⟩))))) else
    (if v < 77713 then
    (if v < 77700 then
    (if v < 77699 then (.side true 0 1 2 15) else (.xor (.input ⟨187,true⟩) (.input ⟨12,true⟩))) else
    (if v < 77712 then (.conj (.xor (.input ⟨185,true⟩) (.input ⟨222,false⟩)) (.input ⟨1638,false⟩)) else (.side true 0 0 1 3))) else
    (if v < 77718 then
    (if v < 77714 then (.bank (.neg (.input ⟨32,false⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨826,true⟩)) else (.conj (.input ⟨136,false⟩) (.input ⟨406,true⟩))) else
    (if v < 77722 then (.side true 0 0 1 4) else (.conj (.input ⟨136,false⟩) (.input ⟨419,false⟩)))))) else
    (if v < 77738 then
    (if v < 77733 then
    (if v < 77727 then
    (if v < 77726 then (.conj (.input ⟨148,false⟩) (.input ⟨511,true⟩)) else (.conj (.input ⟨148,false⟩) (.input ⟨524,true⟩))) else
    (if v < 77731 then (.side true 0 0 1 5) else (.conj (.input ⟨148,false⟩) (.input ⟨524,false⟩)))) else
    (if v < 77736 then
    (if v < 77734 then (.bank (.input ⟨67,false⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨829,true⟩)) else (.conj (.input ⟨159,false⟩) (.input ⟨619,true⟩))) else
    (if v < 77737 then (.side true 0 0 1 6) else (.conj (.input ⟨159,false⟩) (.input ⟨616,false⟩))))) else
    (if v < 77742 then
    (if v < 77740 then
    (if v < 77739 then (.bank (.neg (.input ⟨67,false⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨829,true⟩)) else (.conj (.input ⟨159,false⟩) (.input ⟨619,false⟩))) else
    (if v < 77741 then (.conj (.input ⟨159,false⟩) (.input ⟨629,false⟩)) else (.conj (.input ⟨169,false⟩) (.input ⟨721,true⟩)))) else
    (if v < 77802 then
    (if v < 77794 then (.conj (.input ⟨169,false⟩) (.input ⟨734,true⟩)) else (.side true 0 0 1 14)) else
    (if v < 77829 then (.conj (.input ⟨185,true⟩) (.input ⟨1651,true⟩)) else
    (if v < 77835 then (.side true 0 0 2 5) else (.conj (.input ⟨168,false⟩) (.input ⟨619,true⟩)))))))

private def part20 (v : Nat) : E :=
  if v < 77942 then
    (if v < 77920 then
    (if v < 77907 then
    (if v < 77843 then
    (if v < 77839 then (.side true 0 0 2 6) else (.conj (.input ⟨168,false⟩) (.input ⟨616,false⟩))) else
    (if v < 77906 then (.conj (.input ⟨178,false⟩) (.input ⟨721,true⟩)) else (.side true 0 0 2 15))) else
    (if v < 77917 then
    (if v < 77911 then (.conj (.input ⟨222,false⟩) (.input ⟨1638,false⟩)) else (.conj (.input ⟨223,false⟩) (.input ⟨1743,true⟩))) else
    (if v < 77919 then (.side true 2 0 1 3) else (.bank (.input ⟨44,false⟩) (.neg (.xor (.input ⟨318,true⟩) (.input ⟨32,false⟩))) (.input ⟨839,true⟩))))) else
    (if v < 77929 then
    (if v < 77924 then
    (if v < 77923 then (.side true 2 0 1 4) else (.xor (.input ⟨318,true⟩) (.input ⟨29,true⟩))) else
    (if v < 77925 then (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.input ⟨17,true⟩) (.input ⟨225,false⟩)) else (.conj (.xor (.input ⟨315,true⟩) (.input ⟨330,false⟩)) (.input ⟨525,false⟩)))) else
    (if v < 77939 then
    (if v < 77936 then (.side true 2 0 1 5) else (.xor (.input ⟨318,true⟩) (.input ⟨30,true⟩))) else
    (if v < 77940 then (.bank (.input ⟨67,false⟩) (.neg (.xor (.input ⟨318,true⟩) (.input ⟨32,false⟩))) (.input ⟨841,true⟩)) else (.conj (.xor (.input ⟨316,true⟩) (.input ⟨341,false⟩)) (.input ⟨644,true⟩)))))) else
    (if v < 77952 then
    (if v < 77948 then
    (if v < 77944 then
    (if v < 77943 then (.side true 2 0 1 6) else (.xor (.input ⟨318,true⟩) (.input ⟨30,true⟩))) else
    (if v < 77945 then (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.neg (.input ⟨18,true⟩)) (.input ⟨226,false⟩)) else (.conj (.xor (.input ⟨316,true⟩) (.input ⟨341,false⟩)) (.input ⟨630,true⟩)))) else
    (if v < 77950 then
    (if v < 77949 then (.conj (.xor (.input ⟨316,true⟩) (.input ⟨341,false⟩)) (.input ⟨654,false⟩)) else (.xor (.input ⟨318,true⟩) (.input ⟨31,true⟩))) else
    (if v < 77951 then (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.input ⟨19,true⟩) (.input ⟨227,false⟩)) else (.conj (.xor (.input ⟨317,true⟩) (.input ⟨351,false⟩)) (.input ⟨735,false⟩))))) else
    (if v < 78060 then
    (if v < 78058 then
    (if v < 78056 then (.conj (.xor (.input ⟨317,true⟩) (.input ⟨351,false⟩)) (.input ⟨759,true⟩)) else (.side true 2 0 2 3)) else
    (if v < 78059 then (.bank (.input ⟨54,false⟩) (.neg (.xor (.input ⟨327,true⟩) (.input ⟨41,false⟩))) (.input ⟨1861,true⟩)) else (.side true 2 0 2 4))) else
    (if v < 78062 then
    (if v < 78061 then (.bank (.xor (.input ⟨327,true⟩) (.input ⟨15,true⟩)) (.neg (.input ⟨16,true⟩)) (.input ⟨224,false⟩)) else (.bank (.neg (.input ⟨54,false⟩)) (.neg (.xor (.input ⟨327,true⟩) (.input ⟨41,false⟩))) (.input ⟨1861,true⟩))) else
    (if v < 78065 then (.xor (.input ⟨327,true⟩) (.input ⟨29,true⟩)) else (.conj (.xor (.input ⟨315,true⟩) (.input ⟨339,false⟩)) (.input ⟨539,true⟩))))))

private def part21 (v : Nat) : E :=
  if v < 78211 then
    (if v < 78087 then
    (if v < 78082 then
    (if v < 78072 then
    (if v < 78069 then (.side true 2 0 2 5) else (.xor (.input ⟨327,true⟩) (.input ⟨29,true⟩))) else
    (if v < 78081 then (.conj (.xor (.input ⟨315,true⟩) (.input ⟨339,false⟩)) (.input ⟨539,false⟩)) else (.side true 2 0 2 6))) else
    (if v < 78084 then
    (if v < 78083 then (.xor (.input ⟨327,true⟩) (.input ⟨30,true⟩)) else (.bank (.xor (.input ⟨327,true⟩) (.input ⟨15,true⟩)) (.neg (.input ⟨18,true⟩)) (.input ⟨226,false⟩))) else
    (if v < 78086 then (.conj (.xor (.input ⟨316,true⟩) (.input ⟨350,false⟩)) (.input ⟨630,true⟩)) else (.bank (.neg (.input ⟨77,false⟩)) (.neg (.xor (.input ⟨327,true⟩) (.input ⟨41,false⟩))) (.input ⟨1863,true⟩))))) else
    (if v < 78091 then
    (if v < 78089 then
    (if v < 78088 then (.conj (.xor (.input ⟨316,true⟩) (.input ⟨350,false⟩)) (.input ⟨654,false⟩)) else (.xor (.input ⟨327,true⟩) (.input ⟨31,true⟩))) else
    (if v < 78090 then (.bank (.xor (.input ⟨327,true⟩) (.input ⟨15,true⟩)) (.input ⟨19,true⟩) (.input ⟨227,false⟩)) else (.conj (.xor (.input ⟨317,true⟩) (.input ⟨360,false⟩)) (.input ⟨735,false⟩)))) else
    (if v < 78208 then
    (if v < 78092 then (.bank (.input ⟨87,false⟩) (.neg (.xor (.input ⟨327,true⟩) (.input ⟨41,false⟩))) (.input ⟨1864,true⟩)) else (.conj (.xor (.input ⟨317,true⟩) (.input ⟨360,false⟩)) (.input ⟨759,true⟩))) else
    (if v < 78209 then (.side true 2 1 2 5) else (.xor (.input ⟨369,true⟩) (.input ⟨29,true⟩)))))) else
    (if v < 78229 then
    (if v < 78223 then
    (if v < 78221 then
    (if v < 78212 then (.bank (.xor (.input ⟨369,true⟩) (.input ⟨32,false⟩)) (.neg (.input ⟨56,false⟩)) (.input ⟨840,false⟩)) else (.conj (.xor (.input ⟨330,false⟩) (.input ⟨339,false⟩)) (.input ⟨539,false⟩))) else
    (if v < 78222 then (.side true 2 1 2 6) else (.xor (.input ⟨369,true⟩) (.input ⟨30,true⟩)))) else
    (if v < 78227 then
    (if v < 78226 then (.conj (.xor (.input ⟨341,false⟩) (.input ⟨350,false⟩)) (.input ⟨630,true⟩)) else (.bank (.neg (.input ⟨77,false⟩)) (.neg (.xor (.input ⟨369,true⟩) (.input ⟨41,false⟩))) (.input ⟨1863,true⟩))) else
    (if v < 78228 then (.conj (.xor (.input ⟨341,false⟩) (.input ⟨350,false⟩)) (.input ⟨654,false⟩)) else (.xor (.input ⟨369,true⟩) (.input ⟨31,true⟩))))) else
    (if v < 78344 then
    (if v < 78231 then
    (if v < 78230 then (.conj (.xor (.input ⟨351,false⟩) (.input ⟨360,false⟩)) (.input ⟨735,false⟩)) else (.bank (.input ⟨87,false⟩) (.neg (.xor (.input ⟨369,true⟩) (.input ⟨41,false⟩))) (.input ⟨1864,true⟩))) else
    (if v < 78343 then (.conj (.xor (.input ⟨351,false⟩) (.input ⟨360,false⟩)) (.input ⟨759,true⟩)) else (.side true 3 0 1 3))) else
    (if v < 78348 then
    (if v < 78346 then (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.neg (.input ⟨15,true⟩)) (.input ⟨224,true⟩)) else (.side true 3 0 1 4)) else
    (if v < 78460 then (.bank (.input ⟨56,false⟩) (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.input ⟨851,true⟩)) else
    (if v < 78467 then (.side true 3 0 1 15) else (.xor (.input ⟨422,true⟩) (.input ⟨53,true⟩)))))))

private def part22 (v : Nat) : E :=
  if v < 78628 then
    (if v < 78497 then
    (if v < 78488 then
    (if v < 78485 then
    (if v < 78471 then (.bank (.input ⟨96,true⟩) (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.input ⟨861,true⟩)) else (.conj (.xor (.input ⟨431,true⟩) (.input ⟨464,true⟩)) (.input ⟨1785,true⟩))) else
    (if v < 78486 then (.side true 3 0 2 3) else (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.neg (.input ⟨15,true⟩)) (.input ⟨224,true⟩)))) else
    (if v < 78491 then
    (if v < 78489 then (.side true 3 0 2 4) else (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.input ⟨17,true⟩) (.input ⟨237,false⟩))) else
    (if v < 78494 then (.side true 3 0 2 5) else (.xor (.input ⟨432,true⟩) (.input ⟨42,true⟩))))) else
    (if v < 78506 then
    (if v < 78501 then
    (if v < 78500 then (.conj (.xor (.input ⟨420,true⟩) (.input ⟨444,false⟩)) (.input ⟨655,true⟩)) else (.side true 3 0 2 6)) else
    (if v < 78505 then (.xor (.input ⟨432,true⟩) (.input ⟨42,true⟩)) else (.bank (.neg (.input ⟨77,false⟩)) (.neg (.xor (.input ⟨432,true⟩) (.input ⟨54,false⟩))) (.input ⟨1874,true⟩)))) else
    (if v < 78510 then
    (if v < 78507 then (.conj (.xor (.input ⟨420,true⟩) (.input ⟨444,false⟩)) (.input ⟨665,false⟩)) else (.xor (.input ⟨432,true⟩) (.input ⟨43,true⟩))) else
    (if v < 78511 then (.bank (.input ⟨87,false⟩) (.neg (.xor (.input ⟨432,true⟩) (.input ⟨54,false⟩))) (.input ⟨1875,true⟩)) else (.conj (.xor (.input ⟨421,true⟩) (.input ⟨455,false⟩)) (.input ⟨770,true⟩)))))) else
    (if v < 78643 then
    (if v < 78635 then
    (if v < 78631 then
    (if v < 78629 then (.side true 3 1 2 3) else (.bank (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩)) (.neg (.input ⟨32,false⟩)) (.input ⟨839,true⟩))) else
    (if v < 78634 then (.side true 3 1 2 4) else (.side true 3 1 2 5))) else
    (if v < 78639 then
    (if v < 78637 then (.bank (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩)) (.neg (.input ⟨56,false⟩)) (.input ⟨851,false⟩)) else (.xor (.input ⟨465,true⟩) (.input ⟨42,true⟩))) else
    (if v < 78640 then (.bank (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩)) (.input ⟨67,false⟩) (.input ⟨852,false⟩)) else (.conj (.xor (.input ⟨434,false⟩) (.input ⟨444,false⟩)) (.input ⟨655,true⟩))))) else
    (if v < 78649 then
    (if v < 78645 then
    (if v < 78644 then (.side true 3 1 2 6) else (.xor (.input ⟨465,true⟩) (.input ⟨42,true⟩))) else
    (if v < 78648 then (.conj (.xor (.input ⟨434,false⟩) (.input ⟨444,false⟩)) (.input ⟨631,true⟩)) else (.bank (.neg (.input ⟨77,false⟩)) (.neg (.xor (.input ⟨465,true⟩) (.input ⟨54,false⟩))) (.input ⟨1874,true⟩)))) else
    (if v < 78652 then
    (if v < 78650 then (.conj (.xor (.input ⟨434,false⟩) (.input ⟨444,false⟩)) (.input ⟨665,false⟩)) else (.xor (.input ⟨465,true⟩) (.input ⟨43,true⟩))) else
    (if v < 78653 then (.bank (.input ⟨87,false⟩) (.neg (.xor (.input ⟨465,true⟩) (.input ⟨54,false⟩))) (.input ⟨1875,true⟩)) else (.conj (.xor (.input ⟨445,false⟩) (.input ⟨455,false⟩)) (.input ⟨770,true⟩))))))

private def part23 (v : Nat) : E :=
  if v < 79058 then
    (if v < 78918 then
    (if v < 78787 then
    (if v < 78784 then
    (if v < 78783 then (.side true 4 0 1 4) else (.bank (.xor (.input ⟨527,true⟩) (.input ⟨17,true⟩)) (.neg (.input ⟨16,true⟩)) (.input ⟨237,true⟩))) else
    (if v < 78785 then (.bank (.neg (.input ⟨44,false⟩)) (.neg (.xor (.input ⟨527,true⟩) (.input ⟨56,false⟩))) (.input ⟨851,false⟩)) else (.side true 4 0 1 5))) else
    (if v < 78916 then
    (if v < 78915 then (.bank (.input ⟨67,false⟩) (.neg (.xor (.input ⟨527,true⟩) (.input ⟨56,false⟩))) (.input ⟨862,true⟩)) else (.side true 4 0 2 3)) else
    (if v < 78917 then (.xor (.input ⟨537,true⟩) (.input ⟨29,false⟩)) else (.bank (.xor (.input ⟨537,true⟩) (.input ⟨17,true⟩)) (.neg (.input ⟨15,true⟩)) (.input ⟨225,true⟩))))) else
    (if v < 78930 then
    (if v < 78927 then
    (if v < 78923 then (.conj (.xor (.input ⟨525,true⟩) (.input ⟨549,false⟩)) (.input ⟨315,true⟩)) else (.bank (.input ⟨54,false⟩) (.neg (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) (.input ⟨1873,false⟩))) else
    (if v < 78929 then (.side true 4 0 2 5) else (.bank (.input ⟨77,false⟩) (.neg (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) (.input ⟨1884,true⟩)))) else
    (if v < 78936 then
    (if v < 78933 then (.side true 4 0 2 6) else (.xor (.input ⟨537,true⟩) (.input ⟨55,true⟩))) else
    (if v < 78937 then (.bank (.input ⟨87,false⟩) (.neg (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) (.input ⟨1885,true⟩)) else (.conj (.xor (.input ⟨526,true⟩) (.input ⟨560,false⟩)) (.input ⟨780,true⟩)))))) else
    (if v < 79070 then
    (if v < 79066 then
    (if v < 79061 then
    (if v < 79059 then (.side true 4 1 2 3) else (.xor (.input ⟨570,true⟩) (.input ⟨29,false⟩))) else
    (if v < 79062 then (.bank (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) (.neg (.input ⟨32,false⟩)) (.input ⟨840,true⟩)) else (.conj (.xor (.input ⟨539,false⟩) (.input ⟨549,false⟩)) (.input ⟨330,false⟩)))) else
    (if v < 79068 then
    (if v < 79067 then (.bank (.input ⟨54,false⟩) (.neg (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩))) (.input ⟨1873,false⟩)) else (.side true 4 1 2 4)) else
    (if v < 79069 then (.bank (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) (.neg (.input ⟨44,false⟩)) (.input ⟨851,true⟩)) else (.bank (.neg (.input ⟨54,false⟩)) (.neg (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩))) (.input ⟨1873,false⟩))))) else
    (if v < 79184 then
    (if v < 79182 then
    (if v < 79071 then (.side true 4 1 2 5) else (.bank (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) (.input ⟨67,false⟩) (.input ⟨862,false⟩))) else
    (if v < 79183 then (.side true 5 0 1 0) else (.xor (.input ⟨632,true⟩) (.input ⟨3,false⟩)))) else
    (if v < 79186 then
    (if v < 79185 then (.bank (.input ⟨5,false⟩) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨829,false⟩)) else (.conj (.xor (.input ⟨616,false⟩) (.input ⟨619,false⟩)) (.input ⟨159,true⟩))) else
    (if v < 79187 then (.conj (.xor (.input ⟨616,false⟩) (.input ⟨619,false⟩)) (.input ⟨168,true⟩)) else
    (if v < 79192 then (.xor (.input ⟨632,true⟩) (.input ⟨30,false⟩)) else (.conj (.xor (.input ⟨630,true⟩) (.input ⟨644,false⟩)) (.input ⟨350,true⟩)))))))

private def part24 (v : Nat) : E :=
  if v < 79328 then
    (if v < 79223 then
    (if v < 79201 then
    (if v < 79199 then
    (if v < 79198 then (.xor (.input ⟨632,true⟩) (.input ⟨68,true⟩)) else (.conj (.xor (.input ⟨633,true⟩) (.input ⟨666,true⟩)) (.input ⟨962,true⟩))) else
    (if v < 79200 then (.side true 5 0 1 3) else (.xor (.input ⟨632,true⟩) (.input ⟨30,false⟩)))) else
    (if v < 79221 then
    (if v < 79202 then (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.neg (.input ⟨15,true⟩)) (.input ⟨226,true⟩)) else (.conj (.xor (.input ⟨630,true⟩) (.input ⟨644,false⟩)) (.input ⟨316,true⟩))) else
    (if v < 79222 then (.side true 5 0 1 5) else (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.neg (.input ⟨17,true⟩)) (.input ⟨249,true⟩))))) else
    (if v < 79229 then
    (if v < 79227 then
    (if v < 79226 then (.bank (.neg (.input ⟨56,false⟩)) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨862,false⟩)) else (.side true 5 0 1 8)) else
    (if v < 79228 then (.xor (.input ⟨632,true⟩) (.input ⟨68,true⟩)) else (.bank (.xor (.input ⟨632,true⟩) (.input ⟨18,true⟩)) (.neg (.input ⟨20,true⟩)) (.input ⟨261,false⟩)))) else
    (if v < 79324 then
    (if v < 79317 then (.conj (.xor (.input ⟨633,true⟩) (.input ⟨666,true⟩)) (.input ⟨919,true⟩)) else (.side true 5 0 1 15)) else
    (if v < 79327 then (.xor (.input ⟨632,true⟩) (.input ⟨76,true⟩)) else (.bank (.input ⟨96,true⟩) (.neg (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) (.input ⟨880,true⟩)))))) else
    (if v < 79339 then
    (if v < 79332 then
    (if v < 79330 then
    (if v < 79329 then (.conj (.xor (.input ⟨641,true⟩) (.input ⟨674,true⟩)) (.input ⟨1804,true⟩)) else (.side true 5 0 2 0)) else
    (if v < 79331 then (.xor (.input ⟨642,true⟩) (.input ⟨3,false⟩)) else (.conj (.xor (.input ⟨616,false⟩) (.input ⟨629,false⟩)) (.input ⟨159,true⟩)))) else
    (if v < 79334 then
    (if v < 79333 then (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.input ⟨1851,false⟩)) else (.conj (.xor (.input ⟨616,false⟩) (.input ⟨629,false⟩)) (.input ⟨168,true⟩))) else
    (if v < 79338 then (.xor (.input ⟨642,true⟩) (.input ⟨30,false⟩)) else (.bank (.input ⟨41,false⟩) (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.input ⟨1863,false⟩))))) else
    (if v < 79346 then
    (if v < 79344 then
    (if v < 79340 then (.conj (.xor (.input ⟨630,true⟩) (.input ⟨654,false⟩)) (.input ⟨350,true⟩)) else (.xor (.input ⟨642,true⟩) (.input ⟨68,true⟩))) else
    (if v < 79345 then (.bank (.input ⟨104,false⟩) (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.input ⟨1895,true⟩)) else (.conj (.xor (.input ⟨633,true⟩) (.input ⟨684,false⟩)) (.input ⟨962,true⟩)))) else
    (if v < 79348 then
    (if v < 79347 then (.side true 5 0 2 3) else (.xor (.input ⟨642,true⟩) (.input ⟨30,false⟩))) else
    (if v < 79349 then (.bank (.xor (.input ⟨642,true⟩) (.input ⟨18,true⟩)) (.neg (.input ⟨15,true⟩)) (.input ⟨226,true⟩)) else (.conj (.xor (.input ⟨630,true⟩) (.input ⟨654,false⟩)) (.input ⟨316,true⟩))))))

private def part25 (v : Nat) : E :=
  if v < 79473 then
    (if v < 79365 then
    (if v < 79358 then
    (if v < 79355 then
    (if v < 79354 then (.xor (.input ⟨642,true⟩) (.input ⟨42,false⟩)) else (.bank (.xor (.input ⟨642,true⟩) (.input ⟨18,true⟩)) (.input ⟨16,true⟩) (.input ⟨238,true⟩))) else
    (if v < 79357 then (.conj (.xor (.input ⟨631,true⟩) (.input ⟨665,false⟩)) (.input ⟨420,false⟩)) else (.bank (.input ⟨54,false⟩) (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.input ⟨1874,false⟩)))) else
    (if v < 79360 then
    (if v < 79359 then (.conj (.xor (.input ⟨631,true⟩) (.input ⟨665,false⟩)) (.input ⟨444,true⟩)) else (.side true 5 0 2 4)) else
    (if v < 79364 then (.xor (.input ⟨642,true⟩) (.input ⟨42,false⟩)) else (.bank (.neg (.input ⟨54,false⟩)) (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.input ⟨1874,false⟩))))) else
    (if v < 79465 then
    (if v < 79368 then
    (if v < 79367 then (.conj (.xor (.input ⟨631,true⟩) (.input ⟨665,false⟩)) (.input ⟨444,false⟩)) else (.bank (.input ⟨66,false⟩) (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.input ⟨1884,false⟩))) else
    (if v < 79370 then (.side true 5 0 2 5) else (.bank (.neg (.input ⟨66,false⟩)) (.neg (.xor (.input ⟨642,true⟩) (.input ⟨77,false⟩))) (.input ⟨1884,false⟩)))) else
    (if v < 79469 then
    (if v < 79466 then (.side true 5 0 2 15) else (.xor (.input ⟨642,true⟩) (.input ⟨75,true⟩))) else
    (if v < 79472 then (.conj (.xor (.input ⟨640,true⟩) (.input ⟨719,false⟩)) (.input ⟨1699,false⟩)) else (.xor (.input ⟨642,true⟩) (.input ⟨76,true⟩)))))) else
    (if v < 79482 then
    (if v < 79478 then
    (if v < 79476 then
    (if v < 79474 then (.bank (.xor (.input ⟨642,true⟩) (.input ⟨18,true⟩)) (.input ⟨28,true⟩) (.input ⟨269,false⟩)) else (.conj (.xor (.input ⟨641,true⟩) (.input ⟨720,false⟩)) (.input ⟨1760,false⟩))) else
    (if v < 79477 then (.side true 5 1 2 0) else (.xor (.input ⟨675,true⟩) (.input ⟨3,false⟩)))) else
    (if v < 79480 then
    (if v < 79479 then (.bank (.xor (.input ⟨675,true⟩) (.input ⟨67,false⟩)) (.input ⟨5,false⟩) (.input ⟨829,true⟩)) else (.conj (.xor (.input ⟨619,false⟩) (.input ⟨629,false⟩)) (.input ⟨159,true⟩))) else
    (if v < 79481 then (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.input ⟨1851,false⟩)) else (.conj (.xor (.input ⟨619,false⟩) (.input ⟨629,false⟩)) (.input ⟨168,true⟩))))) else
    (if v < 79495 then
    (if v < 79487 then
    (if v < 79486 then (.xor (.input ⟨675,true⟩) (.input ⟨30,false⟩)) else (.bank (.input ⟨41,false⟩) (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.input ⟨1863,false⟩))) else
    (if v < 79494 then (.conj (.xor (.input ⟨644,false⟩) (.input ⟨654,false⟩)) (.input ⟨350,true⟩)) else (.side true 5 1 2 3))) else
    (if v < 79501 then
    (if v < 79496 then (.xor (.input ⟨675,true⟩) (.input ⟨30,false⟩)) else (.conj (.xor (.input ⟨644,false⟩) (.input ⟨654,false⟩)) (.input ⟨316,true⟩))) else
    (if v < 79502 then (.xor (.input ⟨675,true⟩) (.input ⟨42,false⟩)) else
    (if v < 79503 then (.conj (.xor (.input ⟨655,false⟩) (.input ⟨665,false⟩)) (.input ⟨420,false⟩)) else (.bank (.xor (.input ⟨675,true⟩) (.input ⟨67,false⟩)) (.input ⟨44,false⟩) (.input ⟨852,true⟩)))))))

private def part26 (v : Nat) : E :=
  if v < 79632 then
    (if v < 79520 then
    (if v < 79511 then
    (if v < 79508 then
    (if v < 79507 then (.conj (.xor (.input ⟨655,false⟩) (.input ⟨665,false⟩)) (.input ⟨434,true⟩)) else (.side true 5 1 2 4)) else
    (if v < 79510 then (.xor (.input ⟨675,true⟩) (.input ⟨42,false⟩)) else (.bank (.xor (.input ⟨675,true⟩) (.input ⟨67,false⟩)) (.neg (.input ⟨44,false⟩)) (.input ⟨852,true⟩)))) else
    (if v < 79518 then
    (if v < 79516 then (.conj (.xor (.input ⟨655,false⟩) (.input ⟨665,false⟩)) (.input ⟨434,false⟩)) else (.side true 5 1 2 5)) else
    (if v < 79519 then (.bank (.neg (.input ⟨66,false⟩)) (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.input ⟨1884,false⟩)) else (.side true 5 1 2 6)))) else
    (if v < 79626 then
    (if v < 79624 then
    (if v < 79623 then (.bank (.input ⟨87,false⟩) (.neg (.xor (.input ⟨675,true⟩) (.input ⟨77,false⟩))) (.input ⟨1894,true⟩)) else (.side true 6 0 2 0)) else
    (if v < 79625 then (.xor (.input ⟨747,true⟩) (.input ⟨4,false⟩)) else (.conj (.xor (.input ⟨721,false⟩) (.input ⟨734,false⟩)) (.input ⟨169,true⟩)))) else
    (if v < 79628 then
    (if v < 79627 then (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1852,false⟩)) else (.conj (.xor (.input ⟨721,false⟩) (.input ⟨734,false⟩)) (.input ⟨178,true⟩))) else
    (if v < 79631 then (.xor (.input ⟨747,true⟩) (.input ⟨31,false⟩)) else (.conj (.xor (.input ⟨735,true⟩) (.input ⟨759,false⟩)) (.input ⟨351,true⟩)))))) else
    (if v < 79649 then
    (if v < 79642 then
    (if v < 79640 then
    (if v < 79633 then (.bank (.input ⟨41,false⟩) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1864,false⟩)) else (.conj (.xor (.input ⟨735,true⟩) (.input ⟨759,false⟩)) (.input ⟨360,true⟩))) else
    (if v < 79641 then (.side true 6 0 2 3) else (.xor (.input ⟨747,true⟩) (.input ⟨31,false⟩)))) else
    (if v < 79647 then
    (if v < 79643 then (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.neg (.input ⟨15,true⟩)) (.input ⟨227,true⟩)) else (.conj (.xor (.input ⟨735,true⟩) (.input ⟨759,false⟩)) (.input ⟨317,true⟩))) else
    (if v < 79648 then (.xor (.input ⟨747,true⟩) (.input ⟨43,false⟩)) else (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.input ⟨16,true⟩) (.input ⟨239,true⟩))))) else
    (if v < 79658 then
    (if v < 79654 then
    (if v < 79653 then (.conj (.xor (.input ⟨736,true⟩) (.input ⟨770,false⟩)) (.input ⟨421,false⟩)) else (.side true 6 0 2 4)) else
    (if v < 79657 then (.xor (.input ⟨747,true⟩) (.input ⟨43,false⟩)) else (.conj (.xor (.input ⟨736,true⟩) (.input ⟨770,false⟩)) (.input ⟨445,false⟩)))) else
    (if v < 79660 then
    (if v < 79659 then (.bank (.neg (.input ⟨54,false⟩)) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1875,false⟩)) else (.conj (.xor (.input ⟨736,true⟩) (.input ⟨770,false⟩)) (.input ⟨455,false⟩))) else
    (if v < 79661 then (.xor (.input ⟨747,true⟩) (.input ⟨55,false⟩)) else (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.input ⟨17,true⟩) (.input ⟨250,true⟩))))))

private def part27 (v : Nat) : E :=
  if v < 79785 then
    (if v < 79670 then
    (if v < 79666 then
    (if v < 79664 then
    (if v < 79663 then (.conj (.xor (.input ⟨737,true⟩) (.input ⟨780,false⟩)) (.input ⟨526,false⟩)) else (.conj (.xor (.input ⟨737,true⟩) (.input ⟨780,false⟩)) (.input ⟨550,true⟩))) else
    (if v < 79665 then (.bank (.input ⟨66,false⟩) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1885,false⟩)) else (.conj (.xor (.input ⟨737,true⟩) (.input ⟨780,false⟩)) (.input ⟨560,true⟩)))) else
    (if v < 79668 then
    (if v < 79667 then (.side true 6 0 2 5) else (.xor (.input ⟨747,true⟩) (.input ⟨55,false⟩))) else
    (if v < 79669 then (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.neg (.input ⟨17,true⟩)) (.input ⟨250,true⟩)) else (.conj (.xor (.input ⟨737,true⟩) (.input ⟨780,false⟩)) (.input ⟨526,true⟩))))) else
    (if v < 79677 then
    (if v < 79675 then
    (if v < 79674 then (.conj (.xor (.input ⟨737,true⟩) (.input ⟨780,false⟩)) (.input ⟨550,false⟩)) else (.bank (.input ⟨77,false⟩) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1894,false⟩))) else
    (if v < 79676 then (.side true 6 0 2 6) else (.bank (.xor (.input ⟨747,true⟩) (.input ⟨19,true⟩)) (.neg (.input ⟨18,true⟩)) (.input ⟨260,true⟩)))) else
    (if v < 79781 then
    (if v < 79780 then (.bank (.neg (.input ⟨77,false⟩)) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1894,false⟩)) else (.side true 6 0 1 0)) else
    (if v < 79782 then (.conj (.input ⟨721,false⟩) (.input ⟨169,true⟩)) else (.conj (.input ⟨721,false⟩) (.input ⟨178,true⟩)))))) else
    (if v < 79797 then
    (if v < 79793 then
    (if v < 79791 then
    (if v < 79786 then (.conj (.input ⟨735,true⟩) (.input ⟨351,true⟩)) else (.conj (.input ⟨735,true⟩) (.input ⟨360,true⟩))) else
    (if v < 79792 then (.side true 6 0 1 3) else (.bank (.neg (.input ⟨19,true⟩)) (.neg (.input ⟨15,true⟩)) (.input ⟨227,true⟩)))) else
    (if v < 79795 then
    (if v < 79794 then (.conj (.input ⟨735,true⟩) (.input ⟨317,true⟩)) else (.conj (.input ⟨735,true⟩) (.input ⟨351,false⟩))) else
    (if v < 79796 then (.conj (.input ⟨735,true⟩) (.input ⟨360,false⟩)) else (.bank (.neg (.input ⟨19,true⟩)) (.input ⟨16,true⟩) (.input ⟨239,true⟩))))) else
    (if v < 79813 then
    (if v < 79808 then
    (if v < 79800 then (.conj (.input ⟨736,true⟩) (.input ⟨421,false⟩)) else (.side true 6 0 1 4)) else
    (if v < 79809 then (.conj (.input ⟨737,true⟩) (.input ⟨560,true⟩)) else (.side true 6 0 1 5))) else
    (if v < 79818 then
    (if v < 79817 then (.conj (.input ⟨737,true⟩) (.input ⟨560,false⟩)) else (.side true 6 0 1 8)) else
    (if v < 79819 then (.bank (.neg (.input ⟨19,true⟩)) (.neg (.input ⟨20,true⟩)) (.input ⟨270,false⟩)) else
    (if v < 79880 then (.conj (.input ⟨738,true⟩) (.input ⟨920,true⟩)) else (.side true 6 0 1 15))))))

private def part28 (v : Nat) : E :=
  if v < 79910 then
    (if v < 79895 then
    (if v < 79890 then
    (if v < 79888 then
    (if v < 79886 then (.bank (.neg (.input ⟨19,true⟩)) (.input ⟨28,true⟩) (.input ⟨278,false⟩)) else (.conj (.input ⟨746,true⟩) (.input ⟨1761,false⟩))) else
    (if v < 79889 then (.side true 6 1 2 0) else (.conj (.input ⟨734,false⟩) (.input ⟨169,true⟩)))) else
    (if v < 79893 then
    (if v < 79891 then (.bank (.input ⟨14,false⟩) (.neg (.input ⟨87,false⟩)) (.input ⟨1852,false⟩)) else (.conj (.input ⟨734,false⟩) (.input ⟨178,true⟩))) else
    (if v < 79894 then (.conj (.input ⟨759,false⟩) (.input ⟨351,true⟩)) else (.bank (.input ⟨41,false⟩) (.neg (.input ⟨87,false⟩)) (.input ⟨1864,false⟩))))) else
    (if v < 79906 then
    (if v < 79901 then
    (if v < 79900 then (.conj (.input ⟨759,false⟩) (.input ⟨360,true⟩)) else (.side true 6 1 2 3)) else
    (if v < 79902 then (.conj (.input ⟨759,false⟩) (.input ⟨317,true⟩)) else (.conj (.input ⟨759,false⟩) (.input ⟨351,false⟩)))) else
    (if v < 79908 then
    (if v < 79907 then (.conj (.input ⟨770,false⟩) (.input ⟨445,true⟩)) else (.bank (.input ⟨54,false⟩) (.neg (.input ⟨87,false⟩)) (.input ⟨1875,false⟩))) else
    (if v < 79909 then (.conj (.input ⟨770,false⟩) (.input ⟨455,true⟩)) else (.side true 6 1 2 4))))) else
    (if v < 79923 then
    (if v < 79914 then
    (if v < 79912 then
    (if v < 79911 then (.conj (.input ⟨770,false⟩) (.input ⟨421,true⟩)) else (.conj (.input ⟨770,false⟩) (.input ⟨445,false⟩))) else
    (if v < 79913 then (.bank (.neg (.input ⟨54,false⟩)) (.neg (.input ⟨87,false⟩)) (.input ⟨1875,false⟩)) else (.conj (.input ⟨770,false⟩) (.input ⟨455,false⟩)))) else
    (if v < 79918 then
    (if v < 79915 then (.conj (.input ⟨780,false⟩) (.input ⟨526,false⟩)) else (.conj (.input ⟨780,false⟩) (.input ⟨550,true⟩))) else
    (if v < 79920 then (.side true 6 1 2 5) else (.conj (.input ⟨780,false⟩) (.input ⟨550,false⟩))))) else
    (if v < 80035 then
    (if v < 79991 then
    (if v < 79989 then (.bank (.input ⟨77,false⟩) (.neg (.input ⟨87,false⟩)) (.input ⟨1894,false⟩)) else (.side true 6 1 2 15)) else
    (if v < 79995 then (.conj (.input ⟨824,false⟩) (.input ⟨1707,false⟩)) else (.conj (.input ⟨825,false⟩) (.input ⟨1812,true⟩)))) else
    (if v < 80041 then
    (if v < 80036 then (.side true 8 0 1 6) else (.xor (.input ⟨921,true⟩) (.input ⟨68,false⟩))) else
    (if v < 80042 then (.conj (.xor (.input ⟨919,true⟩) (.input ⟨954,false⟩)) (.input ⟨684,false⟩)) else (.xor (.input ⟨921,true⟩) (.input ⟨78,false⟩))))))

private def part29 (v : Nat) : E :=
  if v < 83017 then
    (if v < 80130 then
    (if v < 80123 then
    (if v < 80117 then
    (if v < 80110 then (.conj (.xor (.input ⟨920,true⟩) (.input ⟨963,false⟩)) (.input ⟨789,true⟩)) else (.side true 8 0 1 14)) else
    (if v < 80122 then (.xor (.input ⟨921,true⟩) (.input ⟨102,true⟩)) else (.conj (.xor (.input ⟨927,true⟩) (.input ⟨977,true⟩)) (.input ⟨1727,true⟩)))) else
    (if v < 80125 then
    (if v < 80124 then (.side true 8 0 1 15) else (.xor (.input ⟨921,true⟩) (.input ⟨102,true⟩))) else
    (if v < 80126 then (.bank (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.neg (.input ⟨27,true⟩)) (.input ⟨285,false⟩)) else (.conj (.xor (.input ⟨927,true⟩) (.input ⟨977,true⟩)) (.input ⟨1658,true⟩))))) else
    (if v < 80137 then
    (if v < 80132 then
    (if v < 80131 then (.xor (.input ⟨921,true⟩) (.input ⟨103,true⟩)) else (.bank (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.input ⟨28,true⟩) (.input ⟨286,false⟩))) else
    (if v < 80135 then (.conj (.xor (.input ⟨928,true⟩) (.input ⟨978,true⟩)) (.input ⟨1763,false⟩)) else (.side true 8 0 2 0))) else
    (if v < 83013 then
    (if v < 83012 then (.bank (.xor (.input ⟨929,true⟩) (.input ⟨20,true⟩)) (.input ⟨15,true⟩) (.input ⟨228,true⟩)) else (.side true 15 0 1 5)) else
    (if v < 83016 then (.xor (.input ⟨1657,true⟩) (.input ⟨64,false⟩)) else (.bank (.neg (.input ⟨56,false⟩)) (.neg (.xor (.input ⟨1657,true⟩) (.input ⟨95,true⟩))) (.input ⟨870,false⟩)))))) else
    (if v < 83121 then
    (if v < 83116 then
    (if v < 83022 then
    (if v < 83019 then (.conj (.xor (.input ⟨1654,true⟩) (.input ⟨1690,false⟩)) (.input ⟨568,true⟩)) else (.xor (.input ⟨1657,true⟩) (.input ⟨75,false⟩))) else
    (if v < 83023 then (.bank (.input ⟨67,false⟩) (.neg (.xor (.input ⟨1657,true⟩) (.input ⟨95,true⟩))) (.input ⟨879,false⟩)) else (.conj (.xor (.input ⟨1655,true⟩) (.input ⟨1699,false⟩)) (.input ⟨673,false⟩)))) else
    (if v < 83119 then
    (if v < 83117 then (.side true 15 0 2 0) else (.xor (.input ⟨1664,true⟩) (.input ⟨12,false⟩))) else
    (if v < 83120 then (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨1664,true⟩) (.input ⟨132,false⟩))) (.input ⟨1860,false⟩)) else (.conj (.xor (.input ⟨1638,false⟩) (.input ⟨1651,false⟩)) (.input ⟨222,true⟩))))) else
    (if v < 83411 then
    (if v < 83126 then
    (if v < 83125 then (.xor (.input ⟨1664,true⟩) (.input ⟨39,false⟩)) else (.bank (.input ⟨41,false⟩) (.neg (.xor (.input ⟨1664,true⟩) (.input ⟨132,false⟩))) (.input ⟨1872,false⟩))) else
    (if v < 83410 then (.conj (.xor (.input ⟨1652,true⟩) (.input ⟨1676,false⟩)) (.input ⟨404,true⟩)) else (.side true 16 0 1 0))) else
    (if v < 83413 then
    (if v < 83412 then (.xor (.input ⟨1762,true⟩) (.input ⟨13,false⟩)) else (.bank (.input ⟨5,false⟩) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨838,false⟩))) else
    (if v < 83414 then (.conj (.xor (.input ⟨1743,false⟩) (.input ⟨1749,false⟩)) (.input ⟨186,false⟩)) else
    (if v < 83415 then (.conj (.xor (.input ⟨1743,false⟩) (.input ⟨1749,false⟩)) (.input ⟨223,true⟩)) else (.xor (.input ⟨1762,true⟩) (.input ⟨40,false⟩)))))))

private def part30 (v : Nat) : E :=
  if v < 83446 then
    (if v < 83430 then
    (if v < 83426 then
    (if v < 83424 then
    (if v < 83421 then (.conj (.xor (.input ⟨1757,true⟩) (.input ⟨1774,false⟩)) (.input ⟨405,true⟩)) else (.xor (.input ⟨1762,true⟩) (.input ⟨103,false⟩))) else
    (if v < 83425 then (.bank (.input ⟨88,true⟩) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨888,false⟩)) else (.conj (.xor (.input ⟨1763,true⟩) (.input ⟨1820,true⟩)) (.input ⟨978,false⟩)))) else
    (if v < 83428 then
    (if v < 83427 then (.conj (.xor (.input ⟨1763,true⟩) (.input ⟨1820,true⟩)) (.input ⟨1007,true⟩)) else (.side true 16 0 1 3)) else
    (if v < 83429 then (.xor (.input ⟨1762,true⟩) (.input ⟨40,false⟩)) else (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.neg (.input ⟨15,true⟩)) (.input ⟨236,true⟩))))) else
    (if v < 83440 then
    (if v < 83435 then
    (if v < 83434 then (.conj (.xor (.input ⟨1757,true⟩) (.input ⟨1774,false⟩)) (.input ⟨326,true⟩)) else (.xor (.input ⟨1762,true⟩) (.input ⟨53,false⟩))) else
    (if v < 83436 then (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨16,true⟩) (.input ⟨248,true⟩)) else (.conj (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩)) (.input ⟨431,false⟩)))) else
    (if v < 83444 then
    (if v < 83441 then (.side true 16 0 1 4) else (.xor (.input ⟨1762,true⟩) (.input ⟨53,false⟩))) else
    (if v < 83445 then (.bank (.neg (.input ⟨44,false⟩)) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨861,false⟩)) else (.conj (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩)) (.input ⟨464,true⟩)))))) else
    (if v < 83460 then
    (if v < 83453 then
    (if v < 83448 then
    (if v < 83447 then (.conj (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩)) (.input ⟨510,false⟩)) else (.xor (.input ⟨1762,true⟩) (.input ⟨65,false⟩))) else
    (if v < 83449 then (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨17,true⟩) (.input ⟨259,true⟩)) else (.conj (.xor (.input ⟨1759,true⟩) (.input ⟨1795,false⟩)) (.input ⟨536,false⟩)))) else
    (if v < 83457 then
    (if v < 83454 then (.side true 16 0 1 5) else (.xor (.input ⟨1762,true⟩) (.input ⟨65,false⟩))) else
    (if v < 83458 then (.bank (.neg (.input ⟨56,false⟩)) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨871,false⟩)) else (.conj (.xor (.input ⟨1759,true⟩) (.input ⟨1795,false⟩)) (.input ⟨569,true⟩))))) else
    (if v < 83467 then
    (if v < 83464 then
    (if v < 83463 then (.xor (.input ⟨1762,true⟩) (.input ⟨76,false⟩)) else (.bank (.input ⟨67,false⟩) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨880,false⟩))) else
    (if v < 83466 then (.conj (.xor (.input ⟨1760,true⟩) (.input ⟨1804,false⟩)) (.input ⟨674,false⟩)) else (.side true 16 0 1 6))) else
    (if v < 83471 then
    (if v < 83470 then (.xor (.input ⟨1762,true⟩) (.input ⟨76,false⟩)) else (.bank (.neg (.input ⟨67,false⟩)) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨880,false⟩))) else
    (if v < 83472 then (.conj (.xor (.input ⟨1760,true⟩) (.input ⟨1804,false⟩)) (.input ⟨674,true⟩)) else (.conj (.xor (.input ⟨1760,true⟩) (.input ⟨1804,false⟩)) (.input ⟨720,false⟩))))))

private def part31 (v : Nat) : E :=
  if v < 83592 then
    (if v < 83576 then
    (if v < 83565 then
    (if v < 83475 then
    (if v < 83474 then (.xor (.input ⟨1762,true⟩) (.input ⟨86,false⟩)) else (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨19,true⟩) (.input ⟨278,true⟩))) else
    (if v < 83564 then (.conj (.xor (.input ⟨1761,true⟩) (.input ⟨1812,false⟩)) (.input ⟨746,false⟩)) else (.side true 16 0 1 15))) else
    (if v < 83567 then
    (if v < 83566 then (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.neg (.input ⟨27,true⟩)) (.input ⟨314,true⟩)) else (.bank (.neg (.input ⟨95,true⟩)) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨916,false⟩))) else
    (if v < 83569 then (.side true 16 0 2 0) else (.conj (.input ⟨1743,false⟩) (.input ⟨223,true⟩))))) else
    (if v < 83580 then
    (if v < 83578 then
    (if v < 83577 then (.conj (.input ⟨1763,true⟩) (.input ⟨978,false⟩)) else (.conj (.input ⟨1763,true⟩) (.input ⟨1007,true⟩))) else
    (if v < 83579 then (.side true 16 0 2 3) else (.bank (.neg (.input ⟨28,true⟩)) (.neg (.input ⟨15,true⟩)) (.input ⟨236,true⟩)))) else
    (if v < 83587 then
    (if v < 83586 then (.conj (.input ⟨1757,true⟩) (.input ⟨326,true⟩)) else (.conj (.input ⟨1758,true⟩) (.input ⟨510,true⟩))) else
    (if v < 83591 then (.side true 16 0 2 4) else (.conj (.input ⟨1758,true⟩) (.input ⟨510,false⟩)))))) else
    (if v < 83700 then
    (if v < 83604 then
    (if v < 83596 then
    (if v < 83593 then (.bank (.neg (.input ⟨28,true⟩)) (.input ⟨17,true⟩) (.input ⟨259,true⟩)) else (.conj (.input ⟨1759,true⟩) (.input ⟨536,false⟩))) else
    (if v < 83600 then (.side true 16 0 2 5) else (.conj (.input ⟨1759,true⟩) (.input ⟨615,false⟩)))) else
    (if v < 83698 then
    (if v < 83696 then (.conj (.input ⟨1760,true⟩) (.input ⟨720,true⟩)) else (.side true 16 1 2 4)) else
    (if v < 83699 then (.bank (.neg (.input ⟨96,true⟩)) (.neg (.input ⟨44,false⟩)) (.input ⟨861,true⟩)) else (.conj (.input ⟨1785,false⟩) (.input ⟨464,true⟩))))) else
    (if v < 83711 then
    (if v < 83705 then
    (if v < 83701 then (.conj (.input ⟨1785,false⟩) (.input ⟨510,false⟩)) else (.conj (.input ⟨1795,false⟩) (.input ⟨536,false⟩))) else
    (if v < 83710 then (.side true 16 1 2 5) else (.conj (.input ⟨1804,false⟩) (.input ⟨641,false⟩)))) else
    (if v < 83714 then
    (if v < 83712 then (.bank (.neg (.input ⟨96,true⟩)) (.input ⟨67,false⟩) (.input ⟨880,true⟩)) else (.conj (.input ⟨1804,false⟩) (.input ⟨674,false⟩))) else
    (if v < 83715 then (.side true 16 1 2 6) else
    (if v < 83719 then (.conj (.input ⟨1804,false⟩) (.input ⟨641,true⟩)) else (.conj (.input ⟨1812,false⟩) (.input ⟨746,false⟩)))))))

def signals (v : Nat) : E :=
  if v < 75171 then
    (if v < 73323 then
    (if v < 65291 then
    (if v < 63872 then
    (if v < 63628 then (part0 v) else (part1 v)) else
    (if v < 64658 then (part2 v) else (part3 v))) else
    (if v < 68331 then
    (if v < 67513 then (part4 v) else (part5 v)) else
    (if v < 68944 then (part6 v) else (part7 v)))) else
    (if v < 74196 then
    (if v < 73801 then
    (if v < 73708 then (part8 v) else (part9 v)) else
    (if v < 73852 then (part10 v) else (part11 v))) else
    (if v < 74678 then
    (if v < 74371 then (part12 v) else (part13 v)) else
    (if v < 74882 then (part14 v) else (part15 v))))) else
    (if v < 79193 then
    (if v < 77838 then
    (if v < 77562 then
    (if v < 75622 then (part16 v) else (part17 v)) else
    (if v < 77607 then (part18 v) else (part19 v))) else
    (if v < 78470 then
    (if v < 78068 then (part20 v) else (part21 v)) else
    (if v < 78782 then (part22 v) else (part23 v)))) else
    (if v < 79885 then
    (if v < 79504 then
    (if v < 79353 then (part24 v) else (part25 v)) else
    (if v < 79662 then (part26 v) else (part27 v))) else
    (if v < 83420 then
    (if v < 80045 then (part28 v) else (part29 v)) else
    (if v < 83473 then (part30 v) else (part31 v)))))

end Db666.ThetaT.LBatch.Claw
