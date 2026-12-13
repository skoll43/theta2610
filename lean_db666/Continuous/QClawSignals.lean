import LClawCheck

/-! Expressions for every auxiliary read by the K₁,₃ subcertificates. -/

namespace Db666.ThetaT.LBatch.Q.ClawTable

open K13 Claw

set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

private def part0 (v : Nat) : E :=
  if v < 63686 then
    (if v < 63628 then
    (if v < 63595 then
    (if v < 63594 then (.xor (.input ⟨228,false⟩) (.input ⟨20,true⟩)) else (.xor (.input ⟨228,false⟩) (.input ⟨15,true⟩))) else
    (if v < 63627 then (.xor (.input ⟨410,true⟩) (.input ⟨1,false⟩)) else (.xor (.input ⟨830,true⟩) (.input ⟨842,true⟩)))) else
    (if v < 63634 then
    (if v < 63633 then (.xor (.input ⟨826,true⟩) (.input ⟨5,false⟩)) else (.xor (.input ⟨1009,true⟩) (.input ⟨6,false⟩))) else
    (if v < 63683 then (.xor (.input ⟨1009,true⟩) (.input ⟨33,false⟩)) else
    (if v < 63684 then (.xor (.input ⟨1645,true⟩) (.input ⟨1670,true⟩)) else (.xor (.input ⟨1639,true⟩) (.input ⟨12,false⟩)))))) else
    (if v < 63697 then
    (if v < 63693 then
    (if v < 63692 then (.xor (.input ⟨1645,false⟩) (.input ⟨1639,false⟩)) else (.xor (.input ⟨1750,true⟩) (.input ⟨1775,true⟩))) else
    (if v < 63695 then (.xor (.input ⟨1744,true⟩) (.input ⟨13,false⟩)) else
    (if v < 63696 then (.xor (.input ⟨1750,false⟩) (.input ⟨1744,false⟩)) else (.xor (.input ⟨1775,false⟩) (.input ⟨103,false⟩))))) else
    (if v < 63703 then
    (if v < 63701 then (.xor (.input ⟨1775,false⟩) (.input ⟨40,false⟩)) else (.xor (.input ⟨1853,true⟩) (.input ⟨1865,true⟩))) else
    (if v < 63753 then (.xor (.input ⟨1848,true⟩) (.input ⟨41,false⟩)) else
    (if v < 63893 then (.xor (.input ⟨270,false⟩) (.input ⟨227,true⟩)) else (.xor (.input ⟨1743,true⟩) (.input ⟨1757,false⟩))))))

private def part1 (v : Nat) : E :=
  if v < 64155 then
    (if v < 63998 then
    (if v < 63995 then
    (if v < 63994 then (.xor (.input ⟨1763,false⟩) (.input ⟨1757,false⟩)) else (.conj (.input ⟨286,false⟩) (.xor (.input ⟨1743,true⟩) (.input ⟨1757,false⟩)))) else
    (if v < 63996 then (.xor (.input ⟨1744,true⟩) (.input ⟨28,true⟩)) else
    (if v < 63997 then (.bank (.xor (.input ⟨1775,false⟩) (.input ⟨103,false⟩)) (.input ⟨20,true⟩) (.input ⟨928,false⟩)) else (.conj (.input ⟨286,false⟩) (.xor (.input ⟨1763,false⟩) (.input ⟨1757,false⟩)))))) else
    (if v < 64151 then
    (if v < 64150 then (.xor (.input ⟨1775,false⟩) (.input ⟨28,true⟩)) else (.bank (.xor (.input ⟨410,true⟩) (.input ⟨1,false⟩)) (.xor (.input ⟨1009,true⟩) (.input ⟨6,false⟩)) (.input ⟨137,true⟩))) else
    (if v < 64152 then (.xor (.input ⟨411,true⟩) (.input ⟨466,true⟩)) else
    (if v < 64153 then (.xor (.input ⟨1010,true⟩) (.input ⟨1035,true⟩)) else (.conj (.xor (.input ⟨411,true⟩) (.input ⟨466,true⟩)) (.xor (.input ⟨1010,true⟩) (.input ⟨1035,true⟩))))))) else
    (if v < 67508 then
    (if v < 67440 then
    (if v < 67422 then (.xor (.neg (.xor (.input ⟨410,true⟩) (.input ⟨1009,true⟩))) (.input ⟨46,true⟩)) else (.xor (.input ⟨1651,true⟩) (.input ⟨1676,true⟩))) else
    (if v < 67462 then (.xor (.input ⟨1727,true⟩) (.input ⟨1676,true⟩)) else
    (if v < 67507 then (.bank (.neg (.xor (.input ⟨1848,true⟩) (.input ⟨41,false⟩))) (.neg (.xor (.input ⟨1775,false⟩) (.input ⟨40,false⟩))) (.input ⟨405,false⟩)) else (.side false 1 1 2 7)))) else
    (if v < 67511 then
    (if v < 67510 then (.xor (.input ⟨228,false⟩) (.input ⟨19,true⟩)) else (.bank (.xor (.input ⟨228,false⟩) (.input ⟨20,true⟩)) (.neg (.input ⟨78,true⟩)) (.input ⟨920,true⟩))) else
    (if v < 67515 then (.conj (.xor (.input ⟨270,false⟩) (.input ⟨227,true⟩)) (.input ⟨738,false⟩)) else
    (if v < 69968 then (.bank (.input ⟨32,false⟩) (.neg (.xor (.input ⟨228,false⟩) (.input ⟨15,true⟩))) (.input ⟨318,false⟩)) else (.side false 9 0 2 9)))))

private def part2 (v : Nat) : E :=
  if v < 73268 then
    (if v < 72573 then
    (if v < 72561 then
    (if v < 69970 then (.bank (.xor (.input ⟨1009,true⟩) (.input ⟨6,false⟩)) (.input ⟨7,false⟩) (.input ⟨188,true⟩)) else (.bank (.input ⟨34,false⟩) (.neg (.xor (.input ⟨1009,true⟩) (.input ⟨33,false⟩))) (.input ⟨370,false⟩))) else
    (if v < 72572 then (.side false 15 0 2 1) else (.xor (.input ⟨1639,true⟩) (.input ⟨132,true⟩)))) else
    (if v < 72703 then
    (if v < 72574 then (.bank (.xor (.input ⟨1639,true⟩) (.input ⟨12,false⟩)) (.neg (.input ⟨14,false⟩)) (.input ⟨222,true⟩)) else (.conj (.xor (.input ⟨1651,true⟩) (.input ⟨1676,true⟩)) (.input ⟨1860,true⟩))) else
    (if v < 72715 then (.side false 15 1 2 1) else
    (if v < 72716 then (.xor (.input ⟨1670,false⟩) (.input ⟨132,true⟩)) else (.conj (.xor (.input ⟨1727,true⟩) (.input ⟨1676,true⟩)) (.input ⟨1860,true⟩)))))) else
    (if v < 73690 then
    (if v < 73546 then
    (if v < 73269 then (.side false 16 1 2 16) else (.bank (.xor (.input ⟨1775,false⟩) (.input ⟨103,false⟩)) (.input ⟨104,false⟩) (.input ⟨1007,true⟩))) else
    (if v < 73548 then (.side false 17 0 2 16) else
    (if v < 73689 then (.bank (.neg (.input ⟨40,false⟩)) (.neg (.xor (.input ⟨1848,true⟩) (.input ⟨41,false⟩))) (.input ⟨405,true⟩)) else (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))))) else
    (if v < 73692 then
    (if v < 73691 then (.xor (.input ⟨327,true⟩) (.input ⟨369,true⟩)) else (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩))) else
    (if v < 73693 then (.xor (.input ⟨318,true⟩) (.input ⟨32,false⟩)) else
    (if v < 73695 then (.xor (.input ⟨318,true⟩) (.input ⟨369,false⟩)) else (.xor (.input ⟨327,true⟩) (.input ⟨41,false⟩))))))

private def part3 (v : Nat) : E :=
  if v < 73707 then
    (if v < 73701 then
    (if v < 73698 then
    (if v < 73697 then (.xor (.input ⟨318,false⟩) (.input ⟨327,false⟩)) else (.xor (.input ⟨369,true⟩) (.input ⟨32,false⟩))) else
    (if v < 73699 then (.xor (.input ⟨369,true⟩) (.input ⟨41,false⟩)) else
    (if v < 73700 then (.xor (.input ⟨432,true⟩) (.input ⟨465,true⟩)) else (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩))))) else
    (if v < 73703 then
    (if v < 73702 then (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩)) else (.xor (.input ⟨422,true⟩) (.input ⟨465,false⟩))) else
    (if v < 73705 then (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) else
    (if v < 73706 then (.xor (.input ⟨422,false⟩) (.input ⟨432,false⟩)) else (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩)))))) else
    (if v < 73712 then
    (if v < 73709 then
    (if v < 73708 then (.xor (.input ⟨465,true⟩) (.input ⟨54,false⟩)) else (.xor (.input ⟨537,true⟩) (.input ⟨570,true⟩))) else
    (if v < 73710 then (.xor (.input ⟨527,true⟩) (.input ⟨17,true⟩)) else
    (if v < 73711 then (.xor (.input ⟨527,true⟩) (.input ⟨56,false⟩)) else (.xor (.input ⟨527,true⟩) (.input ⟨570,false⟩))))) else
    (if v < 73714 then
    (if v < 73713 then (.xor (.input ⟨537,true⟩) (.input ⟨17,true⟩)) else (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) else
    (if v < 73715 then (.xor (.input ⟨527,false⟩) (.input ⟨537,false⟩)) else
    (if v < 73716 then (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) else (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩))))))

private def part4 (v : Nat) : E :=
  if v < 73733 then
    (if v < 73727 then
    (if v < 73723 then
    (if v < 73719 then (.xor (.input ⟨642,true⟩) (.input ⟨675,true⟩)) else (.xor (.input ⟨632,true⟩) (.input ⟨67,false⟩))) else
    (if v < 73724 then (.xor (.input ⟨632,false⟩) (.input ⟨642,false⟩)) else (.xor (.input ⟨675,true⟩) (.input ⟨67,false⟩)))) else
    (if v < 73729 then
    (if v < 73728 then (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩)) else (.xor (.input ⟨929,true⟩) (.input ⟨979,true⟩))) else
    (if v < 73730 then (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) else
    (if v < 73731 then (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩)) else (.xor (.input ⟨921,true⟩) (.input ⟨979,false⟩)))))) else
    (if v < 73744 then
    (if v < 73738 then
    (if v < 73737 then (.xor (.input ⟨929,true⟩) (.input ⟨104,false⟩)) else (.xor (.input ⟨1034,true⟩) (.input ⟨1091,true⟩))) else
    (if v < 73739 then (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) else
    (if v < 73743 then (.xor (.input ⟨1027,true⟩) (.input ⟨89,true⟩)) else (.xor (.input ⟨1027,false⟩) (.input ⟨1034,false⟩))))) else
    (if v < 73746 then
    (if v < 73745 then (.xor (.input ⟨1091,true⟩) (.input ⟨89,true⟩)) else (.xor (.input ⟨1091,true⟩) (.input ⟨111,false⟩))) else
    (if v < 73747 then (.xor (.input ⟨1139,true⟩) (.input ⟨1196,true⟩)) else
    (if v < 73748 then (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) else (.xor (.input ⟨1132,true⟩) (.input ⟨90,true⟩))))))

private def part5 (v : Nat) : E :=
  if v < 73759 then
    (if v < 73754 then
    (if v < 73751 then
    (if v < 73750 then (.xor (.input ⟨1132,true⟩) (.input ⟨1196,false⟩)) else (.xor (.input ⟨1139,true⟩) (.input ⟨22,true⟩))) else
    (if v < 73752 then (.xor (.input ⟨1139,true⟩) (.input ⟨117,false⟩)) else
    (if v < 73753 then (.xor (.input ⟨1132,false⟩) (.input ⟨1139,false⟩)) else (.xor (.input ⟨1196,true⟩) (.input ⟨90,true⟩))))) else
    (if v < 73756 then
    (if v < 73755 then (.xor (.input ⟨1196,true⟩) (.input ⟨117,false⟩)) else (.xor (.input ⟨1244,true⟩) (.input ⟨1301,true⟩))) else
    (if v < 73757 then (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) else
    (if v < 73758 then (.xor (.input ⟨1237,true⟩) (.input ⟨91,true⟩)) else (.xor (.input ⟨1237,true⟩) (.input ⟨1301,false⟩)))))) else
    (if v < 73764 then
    (if v < 73761 then
    (if v < 73760 then (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) else (.xor (.input ⟨1244,true⟩) (.input ⟨122,false⟩))) else
    (if v < 73762 then (.xor (.input ⟨1237,false⟩) (.input ⟨1244,false⟩)) else
    (if v < 73763 then (.xor (.input ⟨1301,true⟩) (.input ⟨91,true⟩)) else (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))))) else
    (if v < 73766 then
    (if v < 73765 then (.xor (.input ⟨1349,true⟩) (.input ⟨1406,true⟩)) else (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩))) else
    (if v < 73767 then (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩)) else
    (if v < 73769 then (.xor (.input ⟨1342,true⟩) (.input ⟨1406,false⟩)) else (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))))))

private def part6 (v : Nat) : E :=
  if v < 73789 then
    (if v < 73778 then
    (if v < 73772 then
    (if v < 73771 then (.xor (.input ⟨1342,false⟩) (.input ⟨1349,false⟩)) else (.xor (.input ⟨1406,true⟩) (.input ⟨92,true⟩))) else
    (if v < 73776 then (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩)) else (.xor (.input ⟨1447,true⟩) (.input ⟨1511,false⟩)))) else
    (if v < 73780 then
    (if v < 73779 then (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩)) else (.xor (.input ⟨1447,false⟩) (.input ⟨1454,false⟩))) else
    (if v < 73781 then (.xor (.input ⟨1511,true⟩) (.input ⟨93,true⟩)) else
    (if v < 73788 then (.xor (.input ⟨1511,true⟩) (.input ⟨129,false⟩)) else (.xor (.input ⟨1552,false⟩) (.input ⟨1559,false⟩)))))) else
    (if v < 73798 then
    (if v < 73794 then
    (if v < 73790 then (.xor (.input ⟨1616,true⟩) (.input ⟨94,true⟩)) else (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩))) else
    (if v < 73796 then (.xor (.input ⟨1657,true⟩) (.input ⟨1721,false⟩)) else
    (if v < 73797 then (.xor (.input ⟨1664,true⟩) (.input ⟨132,false⟩)) else (.xor (.input ⟨1657,false⟩) (.input ⟨1664,false⟩))))) else
    (if v < 73800 then
    (if v < 73799 then (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) else (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) else
    (if v < 73801 then (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) else
    (if v < 73830 then (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩)) else (.xor (.input ⟨511,false⟩) (.input ⟨524,false⟩))))))

private def part7 (v : Nat) : E :=
  if v < 74015 then
    (if v < 73899 then
    (if v < 73895 then
    (if v < 73890 then (.xor (.input ⟨721,false⟩) (.input ⟨734,false⟩)) else (.xor (.input ⟨180,true⟩) (.input ⟨202,false⟩))) else
    (if v < 73896 then (.bank (.neg (.xor (.input ⟨1139,true⟩) (.input ⟨117,false⟩))) (.neg (.xor (.input ⟨187,true⟩) (.input ⟨14,false⟩))) (.input ⟨1855,true⟩)) else
    (if v < 73897 then (.xor (.input ⟨1113,false⟩) (.input ⟨1126,false⟩)) else (.conj (.xor (.input ⟨180,true⟩) (.input ⟨202,false⟩)) (.xor (.input ⟨1113,false⟩) (.input ⟨1126,false⟩)))))) else
    (if v < 73908 then
    (if v < 73907 then (.xor (.neg (.xor (.input ⟨187,true⟩) (.input ⟨1139,true⟩))) (.input ⟨7,true⟩)) else (.xor (.input ⟨181,true⟩) (.input ⟨208,false⟩))) else
    (if v < 73925 then (.xor (.input ⟨1218,false⟩) (.input ⟨1224,false⟩)) else
    (if v < 73981 then (.xor (.input ⟨1323,false⟩) (.input ⟨1329,false⟩)) else (.xor (.input ⟨1638,false⟩) (.input ⟨1651,false⟩)))))) else
    (if v < 74058 then
    (if v < 74050 then
    (if v < 74016 then (.conj (.input ⟨148,false⟩) (.xor (.input ⟨511,false⟩) (.input ⟨524,false⟩))) else (.xor (.input ⟨537,true⟩) (.input ⟨2,true⟩))) else
    (if v < 74051 then (.bank (.neg (.xor (.input ⟨1237,true⟩) (.input ⟨91,true⟩))) (.neg (.input ⟨5,false⟩)) (.input ⟨833,true⟩)) else
    (if v < 74052 then (.conj (.input ⟨181,true⟩) (.xor (.input ⟨1218,false⟩) (.input ⟨1224,false⟩))) else (.xor (.input ⟨1237,true⟩) (.input ⟨8,true⟩))))) else
    (if v < 74060 then
    (if v < 74059 then (.bank (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩))) (.neg (.input ⟨5,false⟩)) (.input ⟨834,true⟩)) else (.conj (.input ⟨182,true⟩) (.xor (.input ⟨1323,false⟩) (.input ⟨1329,false⟩)))) else
    (if v < 74190 then (.xor (.input ⟨1342,true⟩) (.input ⟨9,true⟩)) else
    (if v < 74191 then (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.input ⟨224,false⟩)) else (.bank (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.neg (.xor (.input ⟨318,true⟩) (.input ⟨32,false⟩))) (.input ⟨839,true⟩))))))

private def part8 (v : Nat) : E :=
  if v < 74226 then
    (if v < 74204 then
    (if v < 74202 then
    (if v < 74201 then (.xor (.input ⟨525,true⟩) (.input ⟨539,false⟩)) else (.bank (.xor (.input ⟨318,true⟩) (.input ⟨15,true⟩)) (.xor (.input ⟨537,true⟩) (.input ⟨17,true⟩)) (.input ⟨225,false⟩))) else
    (if v < 74203 then (.xor (.input ⟨525,true⟩) (.input ⟨549,false⟩)) else (.conj (.xor (.input ⟨315,true⟩) (.input ⟨330,false⟩)) (.xor (.input ⟨525,true⟩) (.input ⟨549,false⟩))))) else
    (if v < 74207 then
    (if v < 74205 then (.xor (.input ⟨318,true⟩) (.input ⟨537,true⟩)) else (.xor (.neg (.xor (.input ⟨318,true⟩) (.input ⟨537,true⟩))) (.input ⟨29,true⟩))) else
    (if v < 74223 then (.xor (.input ⟨539,false⟩) (.input ⟨549,false⟩)) else
    (if v < 74225 then (.bank (.xor (.input ⟨675,true⟩) (.input ⟨67,false⟩)) (.neg (.xor (.input ⟨318,true⟩) (.input ⟨32,false⟩))) (.input ⟨841,true⟩)) else (.conj (.xor (.input ⟨316,true⟩) (.input ⟨341,false⟩)) (.xor (.input ⟨644,false⟩) (.input ⟨654,false⟩))))))) else
    (if v < 74359 then
    (if v < 74230 then
    (if v < 74227 then (.xor (.input ⟨318,true⟩) (.input ⟨675,true⟩)) else (.xor (.neg (.xor (.input ⟨318,true⟩) (.input ⟨675,true⟩))) (.input ⟨30,true⟩))) else
    (if v < 74353 then (.xor (.input ⟨735,true⟩) (.input ⟨759,false⟩)) else
    (if v < 74357 then (.xor (.input ⟨1652,true⟩) (.input ⟨1676,false⟩)) else (.bank (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.neg (.xor (.input ⟨318,true⟩) (.input ⟨32,false⟩))) (.input ⟨849,true⟩))))) else
    (if v < 74361 then
    (if v < 74360 then (.conj (.xor (.input ⟨325,true⟩) (.input ⟨367,true⟩)) (.xor (.input ⟨1669,false⟩) (.input ⟨1676,false⟩))) else (.xor (.input ⟨318,true⟩) (.input ⟨1721,true⟩))) else
    (if v < 74365 then (.xor (.neg (.xor (.input ⟨318,true⟩) (.input ⟨1721,true⟩))) (.input ⟨39,true⟩)) else
    (if v < 74409 then (.xor (.input ⟨1757,true⟩) (.input ⟨1774,false⟩)) else (.xor (.input ⟨317,true⟩) (.input ⟨360,false⟩))))))

private def part9 (v : Nat) : E :=
  if v < 74548 then
    (if v < 74534 then
    (if v < 74418 then
    (if v < 74417 then (.bank (.neg (.input ⟨87,false⟩)) (.neg (.xor (.input ⟨327,true⟩) (.input ⟨41,false⟩))) (.input ⟨1864,true⟩)) else (.conj (.xor (.input ⟨317,true⟩) (.input ⟨360,false⟩)) (.input ⟨759,false⟩))) else
    (if v < 74531 then (.xor (.input ⟨327,true⟩) (.input ⟨31,true⟩)) else
    (if v < 74533 then (.bank (.xor (.input ⟨369,true⟩) (.input ⟨32,false⟩)) (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.input ⟨839,false⟩)) else (.bank (.xor (.input ⟨369,true⟩) (.input ⟨32,false⟩)) (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩)) (.input ⟨839,false⟩))))) else
    (if v < 74544 then
    (if v < 74536 then (.bank (.neg (.xor (.input ⟨465,true⟩) (.input ⟨54,false⟩))) (.neg (.xor (.input ⟨369,true⟩) (.input ⟨41,false⟩))) (.input ⟨1861,true⟩)) else (.xor (.input ⟨330,false⟩) (.input ⟨339,false⟩))) else
    (if v < 74545 then (.bank (.xor (.input ⟨369,true⟩) (.input ⟨32,false⟩)) (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) (.input ⟨840,false⟩)) else
    (if v < 74546 then (.bank (.neg (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩))) (.neg (.xor (.input ⟨369,true⟩) (.input ⟨41,false⟩))) (.input ⟨1862,true⟩)) else (.conj (.xor (.input ⟨330,false⟩) (.input ⟨339,false⟩)) (.xor (.input ⟨539,false⟩) (.input ⟨549,false⟩))))))) else
    (if v < 74850 then
    (if v < 74844 then
    (if v < 74687 then (.xor (.neg (.xor (.input ⟨369,true⟩) (.input ⟨570,true⟩))) (.input ⟨29,true⟩)) else (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨537,true⟩) (.input ⟨17,true⟩)) (.input ⟨237,false⟩))) else
    (if v < 74848 then (.xor (.input ⟨1653,true⟩) (.input ⟨1687,false⟩)) else
    (if v < 74849 then (.bank (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.input ⟨860,true⟩)) else (.xor (.input ⟨1680,false⟩) (.input ⟨1687,false⟩))))) else
    (if v < 74852 then
    (if v < 74851 then (.conj (.xor (.input ⟨430,true⟩) (.input ⟨463,true⟩)) (.xor (.input ⟨1680,false⟩) (.input ⟨1687,false⟩))) else (.xor (.input ⟨422,true⟩) (.input ⟨1721,true⟩))) else
    (if v < 74853 then (.xor (.neg (.xor (.input ⟨422,true⟩) (.input ⟨1721,true⟩))) (.input ⟨52,true⟩)) else
    (if v < 74854 then (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨248,false⟩)) else (.bank (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.neg (.xor (.input ⟨422,true⟩) (.input ⟨44,false⟩))) (.input ⟨861,true⟩))))))

private def part10 (v : Nat) : E :=
  if v < 75317 then
    (if v < 75159 then
    (if v < 74857 then
    (if v < 74856 then (.xor (.input ⟨431,true⟩) (.input ⟨464,true⟩)) else (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩))) else
    (if v < 74859 then (.conj (.xor (.input ⟨431,true⟩) (.input ⟨464,true⟩)) (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩))) else (.xor (.neg (.xor (.input ⟨422,true⟩) (.input ⟨1762,true⟩))) (.input ⟨53,true⟩)))) else
    (if v < 75164 then
    (if v < 75163 then (.xor (.input ⟨464,true⟩) (.input ⟨510,false⟩)) else (.conj (.xor (.input ⟨464,true⟩) (.input ⟨510,false⟩)) (.input ⟨1758,true⟩))) else
    (if v < 75314 then (.xor (.input ⟨465,true⟩) (.input ⟨53,true⟩)) else
    (if v < 75316 then (.bank (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.neg (.xor (.input ⟨527,true⟩) (.input ⟨56,false⟩))) (.input ⟨870,true⟩)) else (.conj (.xor (.input ⟨535,true⟩) (.input ⟨568,true⟩)) (.xor (.input ⟨1690,false⟩) (.input ⟨1697,false⟩))))))) else
    (if v < 75466 then
    (if v < 75322 then
    (if v < 75318 then (.xor (.input ⟨527,true⟩) (.input ⟨1721,true⟩)) else (.xor (.neg (.xor (.input ⟨527,true⟩) (.input ⟨1721,true⟩))) (.input ⟨64,true⟩))) else
    (if v < 75461 then (.xor (.input ⟨1759,true⟩) (.input ⟨1795,false⟩)) else
    (if v < 75465 then (.xor (.input ⟨536,true⟩) (.input ⟨615,false⟩)) else (.bank (.xor (.input ⟨537,true⟩) (.input ⟨17,true⟩)) (.neg (.input ⟨28,true⟩)) (.input ⟨259,false⟩))))) else
    (if v < 75475 then
    (if v < 75467 then (.conj (.xor (.input ⟨536,true⟩) (.input ⟨615,false⟩)) (.input ⟨1759,true⟩)) else (.xor (.input ⟨537,true⟩) (.input ⟨65,true⟩))) else
    (if v < 75481 then (.xor (.input ⟨550,false⟩) (.input ⟨560,false⟩)) else
    (if v < 75482 then (.bank (.neg (.input ⟨87,false⟩)) (.neg (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩))) (.input ⟨1885,true⟩)) else (.conj (.xor (.input ⟨550,false⟩) (.input ⟨560,false⟩)) (.input ⟨780,false⟩))))))

private def part11 (v : Nat) : E :=
  if v < 76298 then
    (if v < 76244 then
    (if v < 76122 then
    (if v < 75747 then (.xor (.input ⟨570,true⟩) (.input ⟨55,true⟩)) else (.xor (.input ⟨1760,true⟩) (.input ⟨1804,false⟩))) else
    (if v < 76242 then (.xor (.input ⟨1602,false⟩) (.input ⟨1609,false⟩)) else
    (if v < 76243 then (.bank (.neg (.xor (.input ⟨1139,true⟩) (.input ⟨117,false⟩))) (.neg (.input ⟨87,false⟩)) (.input ⟨1905,true⟩)) else (.conj (.input ⟨804,false⟩) (.xor (.input ⟨1131,true⟩) (.input ⟨1189,false⟩)))))) else
    (if v < 76278 then
    (if v < 76277 then (.xor (.input ⟨1139,true⟩) (.input ⟨80,true⟩)) else (.bank (.neg (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩))) (.neg (.input ⟨87,false⟩)) (.input ⟨1909,true⟩))) else
    (if v < 76279 then (.conj (.input ⟨822,false⟩) (.xor (.input ⟨1602,false⟩) (.input ⟨1609,false⟩))) else
    (if v < 76295 then (.xor (.input ⟨1616,true⟩) (.input ⟨84,true⟩)) else (.bank (.xor (.input ⟨1091,true⟩) (.input ⟨89,true⟩)) (.neg (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩))) (.input ⟨881,true⟩)))))) else
    (if v < 76307 then
    (if v < 76303 then
    (if v < 76299 then (.xor (.input ⟨922,true⟩) (.input ⟨972,true⟩)) else (.xor (.input ⟨1133,true⟩) (.input ⟨1190,true⟩))) else
    (if v < 76305 then (.bank (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.xor (.input ⟨1139,true⟩) (.input ⟨22,true⟩)) (.input ⟨280,false⟩)) else
    (if v < 76306 then (.conj (.xor (.input ⟨922,true⟩) (.input ⟨972,true⟩)) (.xor (.input ⟨1133,true⟩) (.input ⟨1202,false⟩))) else (.xor (.input ⟨921,true⟩) (.input ⟨1139,true⟩))))) else
    (if v < 76331 then
    (if v < 76330 then (.xor (.neg (.xor (.input ⟨921,true⟩) (.input ⟨1139,true⟩))) (.input ⟨97,true⟩)) else (.bank (.xor (.input ⟨921,true⟩) (.input ⟨20,true⟩)) (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.input ⟨282,false⟩))) else
    (if v < 76332 then (.bank (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩))) (.neg (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩))) (.input ⟨884,true⟩)) else
    (if v < 76333 then (.xor (.input ⟨924,true⟩) (.input ⟨974,true⟩)) else (.xor (.input ⟨1343,true⟩) (.input ⟨1400,true⟩))))))

private def part12 (v : Nat) : E :=
  if v < 76611 then
    (if v < 76395 then
    (if v < 76393 then
    (if v < 76336 then (.conj (.xor (.input ⟨924,true⟩) (.input ⟨974,true⟩)) (.xor (.input ⟨1343,true⟩) (.input ⟨1400,true⟩))) else (.xor (.neg (.xor (.input ⟨921,true⟩) (.input ⟨1342,true⟩))) (.input ⟨99,true⟩))) else
    (if v < 76394 then (.bank (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.neg (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩))) (.input ⟨887,true⟩)) else (.xor (.input ⟨1715,true⟩) (.input ⟨1727,false⟩)))) else
    (if v < 76397 then
    (if v < 76396 then (.conj (.xor (.input ⟨927,true⟩) (.input ⟨977,true⟩)) (.xor (.input ⟨1715,true⟩) (.input ⟨1727,false⟩))) else (.xor (.input ⟨921,true⟩) (.input ⟨1721,true⟩))) else
    (if v < 76401 then (.xor (.neg (.xor (.input ⟨921,true⟩) (.input ⟨1721,true⟩))) (.input ⟨102,true⟩)) else
    (if v < 76609 then (.xor (.input ⟨1763,true⟩) (.input ⟨1820,true⟩)) else (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.xor (.input ⟨1139,true⟩) (.input ⟨22,true⟩)) (.input ⟨287,false⟩)))))) else
    (if v < 76617 then
    (if v < 76613 then
    (if v < 76612 then (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.input ⟨288,false⟩)) else (.bank (.neg (.xor (.input ⟨1237,true⟩) (.input ⟨91,true⟩))) (.neg (.xor (.input ⟨1027,true⟩) (.input ⟨89,true⟩))) (.input ⟨890,true⟩))) else
    (if v < 76614 then (.xor (.input ⟨1028,true⟩) (.input ⟨1085,true⟩)) else
    (if v < 76615 then (.xor (.input ⟨1239,true⟩) (.input ⟨1296,true⟩)) else (.conj (.xor (.input ⟨1028,true⟩) (.input ⟨1085,true⟩)) (.xor (.input ⟨1239,true⟩) (.input ⟨1296,true⟩)))))) else
    (if v < 76664 then
    (if v < 76619 then (.xor (.neg (.xor (.input ⟨1027,true⟩) (.input ⟨1237,true⟩))) (.input ⟨105,true⟩)) else (.xor (.input ⟨1239,true⟩) (.input ⟨1312,false⟩))) else
    (if v < 76681 then (.xor (.input ⟨1031,true⟩) (.input ⟨1088,true⟩)) else
    (if v < 76687 then (.xor (.input ⟨1032,true⟩) (.input ⟨1089,true⟩)) else (.xor (.input ⟨1659,true⟩) (.input ⟨1732,false⟩))))))

private def part13 (v : Nat) : E :=
  if v < 76868 then
    (if v < 76854 then
    (if v < 76703 then
    (if v < 76699 then (.xor (.input ⟨1716,true⟩) (.input ⟨1732,false⟩)) else (.xor (.input ⟨1764,true⟩) (.input ⟨1821,true⟩))) else
    (if v < 76704 then (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.neg (.input ⟨28,true⟩)) (.input ⟨293,false⟩)) else
    (if v < 76705 then (.conj (.xor (.input ⟨1033,true⟩) (.input ⟨1090,true⟩)) (.input ⟨1764,true⟩)) else (.xor (.input ⟨1027,true⟩) (.input ⟨110,true⟩))))) else
    (if v < 76863 then
    (if v < 76862 then (.xor (.input ⟨1089,true⟩) (.input ⟨1111,false⟩)) else (.bank (.xor (.input ⟨1091,true⟩) (.input ⟨89,true⟩)) (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.input ⟨894,false⟩))) else
    (if v < 76864 then (.bank (.neg (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) (.neg (.xor (.input ⟨1091,true⟩) (.input ⟨111,false⟩))) (.input ⟨1923,true⟩)) else
    (if v < 76866 then (.conj (.xor (.input ⟨1089,true⟩) (.input ⟨1111,false⟩)) (.xor (.input ⟨1716,true⟩) (.input ⟨1732,false⟩))) else (.xor (.neg (.xor (.input ⟨1091,true⟩) (.input ⟨1721,true⟩))) (.input ⟨109,true⟩)))))) else
    (if v < 76947 then
    (if v < 76944 then
    (if v < 76940 then (.xor (.input ⟨1090,true⟩) (.input ⟨1112,false⟩)) else (.xor (.input ⟨1660,true⟩) (.input ⟨1736,false⟩))) else
    (if v < 76945 then (.bank (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.neg (.xor (.input ⟨1132,true⟩) (.input ⟨90,true⟩))) (.input ⟨900,true⟩)) else
    (if v < 76946 then (.xor (.input ⟨1717,true⟩) (.input ⟨1736,false⟩)) else (.conj (.xor (.input ⟨1137,true⟩) (.input ⟨1194,true⟩)) (.xor (.input ⟨1717,true⟩) (.input ⟨1736,false⟩)))))) else
    (if v < 76952 then
    (if v < 76948 then (.xor (.input ⟨1132,true⟩) (.input ⟨1721,true⟩)) else (.xor (.neg (.xor (.input ⟨1132,true⟩) (.input ⟨1721,true⟩))) (.input ⟨115,true⟩))) else
    (if v < 76965 then (.xor (.input ⟨1765,true⟩) (.input ⟨1822,true⟩)) else
    (if v < 77079 then (.bank (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.neg (.xor (.input ⟨1139,true⟩) (.input ⟨117,false⟩))) (.input ⟨1924,true⟩)) else (.xor (.input ⟨1194,true⟩) (.input ⟨1216,false⟩))))))

private def part14 (v : Nat) : E :=
  if v < 77153 then
    (if v < 77091 then
    (if v < 77089 then
    (if v < 77088 then (.bank (.xor (.input ⟨1196,true⟩) (.input ⟨90,true⟩)) (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.input ⟨900,false⟩)) else (.bank (.neg (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) (.neg (.xor (.input ⟨1196,true⟩) (.input ⟨117,false⟩))) (.input ⟨1928,true⟩))) else
    (if v < 77090 then (.conj (.xor (.input ⟨1194,true⟩) (.input ⟨1216,false⟩)) (.xor (.input ⟨1717,true⟩) (.input ⟨1736,false⟩))) else (.xor (.input ⟨1196,true⟩) (.input ⟨1721,true⟩)))) else
    (if v < 77142 then
    (if v < 77093 then (.xor (.neg (.xor (.input ⟨1196,true⟩) (.input ⟨1721,true⟩))) (.input ⟨115,true⟩)) else (.xor (.input ⟨1195,true⟩) (.input ⟨1217,false⟩))) else
    (if v < 77148 then (.xor (.input ⟨1242,true⟩) (.input ⟨1299,true⟩)) else
    (if v < 77152 then (.xor (.input ⟨1661,true⟩) (.input ⟨1739,false⟩)) else (.bank (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.neg (.xor (.input ⟨1237,true⟩) (.input ⟨91,true⟩))) (.input ⟨905,true⟩)))))) else
    (if v < 77158 then
    (if v < 77155 then
    (if v < 77154 then (.xor (.input ⟨1718,true⟩) (.input ⟨1739,false⟩)) else (.conj (.xor (.input ⟨1242,true⟩) (.input ⟨1299,true⟩)) (.xor (.input ⟨1718,true⟩) (.input ⟨1739,false⟩)))) else
    (if v < 77156 then (.xor (.input ⟨1237,true⟩) (.input ⟨1721,true⟩)) else
    (if v < 77157 then (.xor (.neg (.xor (.input ⟨1237,true⟩) (.input ⟨1721,true⟩))) (.input ⟨120,true⟩)) else (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨304,false⟩))))) else
    (if v < 77160 then
    (if v < 77159 then (.bank (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.neg (.xor (.input ⟨1237,true⟩) (.input ⟨91,true⟩))) (.input ⟨906,true⟩)) else (.xor (.input ⟨1243,true⟩) (.input ⟨1300,true⟩))) else
    (if v < 77161 then (.xor (.input ⟨1766,true⟩) (.input ⟨1823,true⟩)) else
    (if v < 77163 then (.conj (.xor (.input ⟨1243,true⟩) (.input ⟨1300,true⟩)) (.xor (.input ⟨1766,true⟩) (.input ⟨1823,true⟩))) else (.xor (.neg (.xor (.input ⟨1237,true⟩) (.input ⟨1762,true⟩))) (.input ⟨121,true⟩))))))

private def part15 (v : Nat) : E :=
  if v < 77269 then
    (if v < 77226 then
    (if v < 77213 then
    (if v < 77212 then (.bank (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.input ⟨300,false⟩)) else (.bank (.neg (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) (.neg (.xor (.input ⟨1244,true⟩) (.input ⟨122,false⟩))) (.input ⟨1932,true⟩))) else
    (if v < 77214 then (.conj (.xor (.input ⟨1242,true⟩) (.input ⟨1321,false⟩)) (.xor (.input ⟨1718,true⟩) (.input ⟨1739,false⟩))) else
    (if v < 77215 then (.xor (.input ⟨1244,true⟩) (.input ⟨1721,true⟩)) else (.xor (.neg (.xor (.input ⟨1244,true⟩) (.input ⟨1721,true⟩))) (.input ⟨120,true⟩))))) else
    (if v < 77259 then
    (if v < 77227 then (.bank (.xor (.input ⟨1301,true⟩) (.input ⟨91,true⟩)) (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩))) (.input ⟨902,false⟩)) else (.bank (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))) (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.input ⟨1929,true⟩))) else
    (if v < 77267 then (.xor (.input ⟨1299,true⟩) (.input ⟨1321,false⟩)) else
    (if v < 77268 then (.bank (.xor (.input ⟨1301,true⟩) (.input ⟨91,true⟩)) (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.input ⟨905,false⟩)) else (.bank (.neg (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨122,false⟩))) (.input ⟨1932,true⟩)))))) else
    (if v < 77285 then
    (if v < 77273 then
    (if v < 77271 then (.conj (.xor (.input ⟨1299,true⟩) (.input ⟨1321,false⟩)) (.xor (.input ⟨1718,true⟩) (.input ⟨1739,false⟩))) else (.xor (.neg (.xor (.input ⟨1301,true⟩) (.input ⟨1721,true⟩))) (.input ⟨120,true⟩))) else
    (if v < 77277 then (.xor (.input ⟨1300,true⟩) (.input ⟨1322,false⟩)) else
    (if v < 77278 then (.conj (.xor (.input ⟨1300,true⟩) (.input ⟨1322,false⟩)) (.input ⟨1766,true⟩)) else (.xor (.input ⟨1301,true⟩) (.input ⟨121,true⟩))))) else
    (if v < 77315 then
    (if v < 77299 then (.bank (.xor (.input ⟨1511,true⟩) (.input ⟨93,true⟩)) (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩))) (.input ⟨907,true⟩)) else (.xor (.input ⟨1614,true⟩) (.input ⟨1636,false⟩))) else
    (if v < 77316 then (.bank (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩))) (.input ⟨909,true⟩)) else
    (if v < 77317 then (.xor (.input ⟨1719,true⟩) (.input ⟨1741,false⟩)) else (.conj (.xor (.input ⟨1347,true⟩) (.input ⟨1404,true⟩)) (.xor (.input ⟨1719,true⟩) (.input ⟨1741,false⟩)))))))

private def part16 (v : Nat) : E :=
  if v < 77328 then
    (if v < 77322 then
    (if v < 77320 then
    (if v < 77319 then (.xor (.input ⟨1342,true⟩) (.input ⟨1721,true⟩)) else (.xor (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨1721,true⟩))) (.input ⟨124,true⟩))) else
    (if v < 77321 then (.bank (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨308,false⟩)) else (.bank (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨92,true⟩))) (.input ⟨910,true⟩)))) else
    (if v < 77324 then
    (if v < 77323 then (.xor (.input ⟨1348,true⟩) (.input ⟨1405,true⟩)) else (.xor (.input ⟨1767,true⟩) (.input ⟨1824,true⟩))) else
    (if v < 77326 then (.conj (.xor (.input ⟨1348,true⟩) (.input ⟨1405,true⟩)) (.xor (.input ⟨1767,true⟩) (.input ⟨1824,true⟩))) else
    (if v < 77327 then (.xor (.neg (.xor (.input ⟨1342,true⟩) (.input ⟨1762,true⟩))) (.input ⟨125,true⟩)) else (.bank (.xor (.input ⟨1342,true⟩) (.input ⟨24,true⟩)) (.neg (.input ⟨28,true⟩)) (.input ⟨308,false⟩)))))) else
    (if v < 77404 then
    (if v < 77394 then
    (if v < 77329 then (.conj (.xor (.input ⟨1348,true⟩) (.input ⟨1405,true⟩)) (.input ⟨1767,true⟩)) else (.xor (.input ⟨1342,true⟩) (.input ⟨125,true⟩))) else
    (if v < 77402 then (.xor (.input ⟨1404,true⟩) (.input ⟨1426,false⟩)) else
    (if v < 77403 then (.bank (.xor (.input ⟨1406,true⟩) (.input ⟨92,true⟩)) (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.input ⟨909,false⟩)) else (.bank (.neg (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.input ⟨1935,true⟩))))) else
    (if v < 77408 then
    (if v < 77406 then (.conj (.xor (.input ⟨1404,true⟩) (.input ⟨1426,false⟩)) (.xor (.input ⟨1719,true⟩) (.input ⟨1741,false⟩))) else (.xor (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨1721,true⟩))) (.input ⟨124,true⟩))) else
    (if v < 77412 then (.xor (.input ⟨1405,true⟩) (.input ⟨1427,false⟩)) else
    (if v < 77413 then (.conj (.xor (.input ⟨1405,true⟩) (.input ⟨1427,false⟩)) (.input ⟨1767,true⟩)) else (.xor (.input ⟨1406,true⟩) (.input ⟨125,true⟩))))))

private def part17 (v : Nat) : E :=
  if v < 77634 then
    (if v < 77542 then
    (if v < 77502 then
    (if v < 77498 then (.bank (.neg (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩))) (.neg (.xor (.input ⟨1454,true⟩) (.input ⟨129,false⟩))) (.input ⟨1936,true⟩)) else (.xor (.input ⟨1510,true⟩) (.input ⟨1532,false⟩))) else
    (if v < 77503 then (.conj (.xor (.input ⟨1510,true⟩) (.input ⟨1532,false⟩)) (.input ⟨1768,true⟩)) else
    (if v < 77514 then (.xor (.input ⟨1511,true⟩) (.input ⟨128,true⟩)) else (.xor (.input ⟨1769,true⟩) (.input ⟨1826,true⟩))))) else
    (if v < 77544 then
    (if v < 77543 then (.bank (.xor (.input ⟨1616,true⟩) (.input ⟨94,true⟩)) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨915,false⟩)) else (.xor (.input ⟨1615,true⟩) (.input ⟨1637,false⟩))) else
    (if v < 77546 then (.conj (.xor (.input ⟨1615,true⟩) (.input ⟨1637,false⟩)) (.xor (.input ⟨1769,true⟩) (.input ⟨1826,true⟩))) else
    (if v < 77633 then (.xor (.neg (.xor (.input ⟨1616,true⟩) (.input ⟨1762,true⟩))) (.input ⟨130,true⟩)) else (.side true 0 1 2 10))))) else
    (if v < 77715 then
    (if v < 77640 then
    (if v < 77635 then (.xor (.input ⟨187,true⟩) (.input ⟨7,true⟩)) else (.conj (.xor (.input ⟨180,true⟩) (.input ⟨202,false⟩)) (.input ⟨1113,false⟩))) else
    (if v < 77641 then (.xor (.input ⟨187,true⟩) (.input ⟨8,true⟩)) else
    (if v < 77712 then (.conj (.xor (.input ⟨181,true⟩) (.input ⟨208,false⟩)) (.input ⟨1218,true⟩)) else (.side true 0 0 1 3)))) else
    (if v < 77727 then
    (if v < 77716 then (.bank (.input ⟨44,false⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨827,true⟩)) else (.conj (.input ⟨136,false⟩) (.input ⟨409,true⟩))) else
    (if v < 77728 then (.side true 0 0 1 5) else
    (if v < 77729 then (.conj (.input ⟨148,false⟩) (.input ⟨511,false⟩)) else (.bank (.neg (.input ⟨56,false⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨828,true⟩))))))

private def part18 (v : Nat) : E :=
  if v < 77764 then
    (if v < 77746 then
    (if v < 77734 then
    (if v < 77733 then (.conj (.input ⟨148,false⟩) (.input ⟨514,false⟩)) else (.bank (.input ⟨67,false⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨829,true⟩))) else
    (if v < 77743 then (.conj (.input ⟨159,false⟩) (.input ⟨619,true⟩)) else (.side true 0 0 1 8))) else
    (if v < 77758 then
    (if v < 77747 then (.bank (.input ⟨89,true⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨831,true⟩)) else (.conj (.input ⟨179,true⟩) (.input ⟨1014,true⟩))) else
    (if v < 77759 then (.side true 0 0 1 10) else
    (if v < 77763 then (.conj (.input ⟨180,true⟩) (.input ⟨1113,false⟩)) else (.conj (.input ⟨181,true⟩) (.input ⟨1218,true⟩)))))) else
    (if v < 77803 then
    (if v < 77794 then
    (if v < 77765 then (.bank (.input ⟨91,true⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨833,true⟩)) else (.conj (.input ⟨181,true⟩) (.input ⟨1224,true⟩))) else
    (if v < 77795 then (.side true 0 0 1 14) else
    (if v < 77799 then (.conj (.input ⟨184,true⟩) (.input ⟨1533,false⟩)) else (.conj (.input ⟨185,true⟩) (.input ⟨1638,true⟩))))) else
    (if v < 77806 then
    (if v < 77805 then (.side true 0 0 1 15) else (.bank (.neg (.input ⟨95,true⟩)) (.neg (.input ⟨5,false⟩)) (.input ⟨837,true⟩))) else
    (if v < 77809 then (.conj (.input ⟨185,true⟩) (.input ⟨1644,false⟩)) else
    (if v < 77810 then (.bank (.input ⟨96,true⟩) (.neg (.input ⟨5,false⟩)) (.input ⟨838,true⟩)) else (.conj (.input ⟨186,true⟩) (.input ⟨1749,true⟩))))))

private def part19 (v : Nat) : E :=
  if v < 78748 then
    (if v < 78347 then
    (if v < 77923 then
    (if v < 77922 then (.side true 2 0 1 4) else (.bank (.neg (.input ⟨44,false⟩)) (.neg (.xor (.input ⟨318,true⟩) (.input ⟨32,false⟩))) (.input ⟨839,true⟩))) else
    (if v < 77928 then (.xor (.input ⟨318,true⟩) (.input ⟨29,true⟩)) else
    (if v < 78346 then (.conj (.xor (.input ⟨315,true⟩) (.input ⟨330,false⟩)) (.input ⟨549,true⟩)) else (.side true 3 0 1 4)))) else
    (if v < 78489 then
    (if v < 78488 then (.bank (.xor (.input ⟨422,true⟩) (.input ⟨16,true⟩)) (.input ⟨17,true⟩) (.input ⟨237,false⟩)) else (.side true 3 0 2 4)) else
    (if v < 78745 then (.bank (.xor (.input ⟨432,true⟩) (.input ⟨16,true⟩)) (.input ⟨17,true⟩) (.input ⟨237,false⟩)) else
    (if v < 78746 then (.side true 3 1 2 15) else (.xor (.input ⟨465,true⟩) (.input ⟨52,true⟩)))))) else
    (if v < 78773 then
    (if v < 78752 then
    (if v < 78749 then (.bank (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩)) (.neg (.input ⟨95,true⟩)) (.input ⟨860,false⟩)) else (.conj (.xor (.input ⟨463,true⟩) (.input ⟨509,false⟩)) (.input ⟨1680,false⟩))) else
    (if v < 78754 then (.xor (.input ⟨465,true⟩) (.input ⟨53,true⟩)) else
    (if v < 78755 then (.bank (.xor (.input ⟨465,true⟩) (.input ⟨44,false⟩)) (.input ⟨96,true⟩) (.input ⟨861,false⟩)) else (.conj (.xor (.input ⟨464,true⟩) (.input ⟨510,false⟩)) (.input ⟨1785,true⟩))))) else
    (if v < 78775 then
    (if v < 78774 then (.side true 4 0 1 3) else (.xor (.input ⟨527,true⟩) (.input ⟨29,false⟩))) else
    (if v < 78776 then (.bank (.xor (.input ⟨527,true⟩) (.input ⟨17,true⟩)) (.neg (.input ⟨15,true⟩)) (.input ⟨225,true⟩)) else
    (if v < 78785 then (.conj (.xor (.input ⟨525,true⟩) (.input ⟨539,false⟩)) (.input ⟨315,true⟩)) else (.side true 4 0 1 5)))))

private def part20 (v : Nat) : E :=
  if v < 78927 then
    (if v < 78901 then
    (if v < 78898 then
    (if v < 78787 then (.bank (.xor (.input ⟨527,true⟩) (.input ⟨17,true⟩)) (.input ⟨18,true⟩) (.input ⟨249,false⟩)) else (.bank (.input ⟨67,false⟩) (.neg (.xor (.input ⟨527,true⟩) (.input ⟨56,false⟩))) (.input ⟨862,true⟩))) else
    (if v < 78899 then (.side true 4 0 2 0) else (.xor (.input ⟨537,true⟩) (.input ⟨2,false⟩)))) else
    (if v < 78903 then
    (if v < 78902 then (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) (.input ⟨1850,false⟩)) else (.conj (.xor (.input ⟨511,false⟩) (.input ⟨524,false⟩)) (.input ⟨157,true⟩))) else
    (if v < 78907 then (.xor (.input ⟨537,true⟩) (.input ⟨29,false⟩)) else
    (if v < 78908 then (.bank (.input ⟨41,false⟩) (.neg (.xor (.input ⟨537,true⟩) (.input ⟨66,false⟩))) (.input ⟨1862,false⟩)) else (.conj (.xor (.input ⟨525,true⟩) (.input ⟨549,false⟩)) (.input ⟨339,true⟩)))))) else
    (if v < 79174 then
    (if v < 79069 then
    (if v < 79067 then (.side true 4 0 2 5) else (.side true 4 1 2 4)) else
    (if v < 79171 then (.bank (.neg (.input ⟨54,false⟩)) (.neg (.xor (.input ⟨570,true⟩) (.input ⟨66,false⟩))) (.input ⟨1873,false⟩)) else
    (if v < 79172 then (.side true 4 1 2 15) else (.xor (.input ⟨570,true⟩) (.input ⟨64,true⟩))))) else
    (if v < 79178 then
    (if v < 79175 then (.bank (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) (.neg (.input ⟨95,true⟩)) (.input ⟨870,false⟩)) else (.conj (.xor (.input ⟨568,true⟩) (.input ⟨614,false⟩)) (.input ⟨1690,false⟩))) else
    (if v < 79180 then (.xor (.input ⟨570,true⟩) (.input ⟨65,true⟩)) else
    (if v < 79181 then (.bank (.xor (.input ⟨570,true⟩) (.input ⟨56,false⟩)) (.input ⟨96,true⟩) (.input ⟨871,false⟩)) else (.conj (.xor (.input ⟨569,true⟩) (.input ⟨615,false⟩)) (.input ⟨1795,true⟩))))))

private def part21 (v : Nat) : E :=
  if v < 79900 then
    (if v < 79632 then
    (if v < 79626 then
    (if v < 79624 then (.side true 6 0 2 0) else (.xor (.input ⟨747,true⟩) (.input ⟨4,false⟩))) else
    (if v < 79627 then (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1852,false⟩)) else
    (if v < 79628 then (.conj (.xor (.input ⟨721,false⟩) (.input ⟨734,false⟩)) (.input ⟨178,true⟩)) else (.xor (.input ⟨747,true⟩) (.input ⟨31,false⟩))))) else
    (if v < 79888 then
    (if v < 79633 then (.bank (.input ⟨41,false⟩) (.neg (.xor (.input ⟨747,true⟩) (.input ⟨87,false⟩))) (.input ⟨1864,false⟩)) else (.conj (.xor (.input ⟨735,true⟩) (.input ⟨759,false⟩)) (.input ⟨360,true⟩))) else
    (if v < 79890 then (.side true 6 1 2 0) else
    (if v < 79891 then (.bank (.input ⟨14,false⟩) (.neg (.input ⟨87,false⟩)) (.input ⟨1852,false⟩)) else (.conj (.input ⟨734,false⟩) (.input ⟨178,true⟩)))))) else
    (if v < 79918 then
    (if v < 79906 then
    (if v < 79902 then (.side true 6 1 2 3) else (.conj (.input ⟨759,false⟩) (.input ⟨351,false⟩))) else
    (if v < 79909 then (.conj (.input ⟨770,false⟩) (.input ⟨445,true⟩)) else
    (if v < 79911 then (.side true 6 1 2 4) else (.conj (.input ⟨770,false⟩) (.input ⟨445,false⟩))))) else
    (if v < 79923 then
    (if v < 79920 then (.side true 6 1 2 5) else (.conj (.input ⟨780,false⟩) (.input ⟨550,false⟩))) else
    (if v < 80049 then (.bank (.input ⟨77,false⟩) (.neg (.input ⟨87,false⟩)) (.input ⟨1894,false⟩)) else
    (if v < 80051 then (.side true 8 0 1 9) else (.bank (.neg (.input ⟨89,true⟩)) (.neg (.xor (.input ⟨921,true⟩) (.input ⟨88,true⟩))) (.input ⟨881,true⟩))))))

private def part22 (v : Nat) : E :=
  if v < 80490 then
    (if v < 80479 then
    (if v < 80135 then
    (if v < 80057 then (.xor (.input ⟨921,true⟩) (.input ⟨97,true⟩)) else (.conj (.xor (.input ⟨922,true⟩) (.input ⟨972,true⟩)) (.input ⟨1202,true⟩))) else
    (if v < 80136 then (.side true 8 0 2 0) else (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨929,true⟩) (.input ⟨104,false⟩))) (.input ⟨1853,false⟩)))) else
    (if v < 80482 then
    (if v < 80480 then (.side true 9 0 1 9) else (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.input ⟨22,true⟩) (.input ⟨287,false⟩))) else
    (if v < 80483 then (.side true 9 0 1 10) else
    (if v < 80485 then (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.neg (.input ⟨22,true⟩)) (.input ⟨287,false⟩)) else (.xor (.input ⟨1027,true⟩) (.input ⟨105,true⟩)))))) else
    (if v < 80537 then
    (if v < 80531 then
    (if v < 80530 then (.conj (.xor (.input ⟨1028,true⟩) (.input ⟨1085,true⟩)) (.input ⟨1312,true⟩)) else (.side true 9 0 1 14)) else
    (if v < 80532 then (.xor (.input ⟨1027,true⟩) (.input ⟨108,true⟩)) else
    (if v < 80533 then (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.neg (.input ⟨26,true⟩)) (.input ⟨291,false⟩)) else (.conj (.xor (.input ⟨1031,true⟩) (.input ⟨1088,true⟩)) (.input ⟨1554,true⟩))))) else
    (if v < 80539 then
    (if v < 80538 then (.xor (.input ⟨1027,true⟩) (.input ⟨109,true⟩)) else (.bank (.xor (.input ⟨1027,true⟩) (.input ⟨21,true⟩)) (.input ⟨27,true⟩) (.input ⟨292,false⟩))) else
    (if v < 80764 then (.conj (.xor (.input ⟨1032,true⟩) (.input ⟨1089,true⟩)) (.input ⟨1659,false⟩)) else
    (if v < 80765 then (.side true 9 1 2 9) else (.bank (.xor (.input ⟨1091,true⟩) (.input ⟨89,true⟩)) (.input ⟨90,true⟩) (.input ⟨889,false⟩))))))

private def part23 (v : Nat) : E :=
  if v < 80909 then
    (if v < 80837 then
    (if v < 80831 then
    (if v < 80829 then (.side true 9 1 2 15) else (.xor (.input ⟨1091,true⟩) (.input ⟨109,true⟩))) else
    (if v < 80832 then (.bank (.xor (.input ⟨1091,true⟩) (.input ⟨89,true⟩)) (.neg (.input ⟨95,true⟩)) (.input ⟨894,false⟩)) else
    (if v < 80835 then (.conj (.xor (.input ⟨1089,true⟩) (.input ⟨1111,false⟩)) (.input ⟨1716,true⟩)) else (.xor (.input ⟨1091,true⟩) (.input ⟨110,true⟩))))) else
    (if v < 80906 then
    (if v < 80838 then (.bank (.xor (.input ⟨1091,true⟩) (.input ⟨89,true⟩)) (.input ⟨96,true⟩) (.input ⟨895,false⟩)) else (.conj (.xor (.input ⟨1090,true⟩) (.input ⟨1112,false⟩)) (.input ⟨1821,false⟩))) else
    (if v < 80907 then (.side true 10 0 1 8) else
    (if v < 80908 then (.xor (.input ⟨1132,true⟩) (.input ⟨97,false⟩)) else (.bank (.xor (.input ⟨1132,true⟩) (.input ⟨22,true⟩)) (.neg (.input ⟨20,true⟩)) (.input ⟨280,true⟩)))))) else
    (if v < 81203 then
    (if v < 80917 then
    (if v < 80915 then (.conj (.xor (.input ⟨1133,true⟩) (.input ⟨1190,true⟩)) (.input ⟨922,true⟩)) else (.side true 10 0 1 9)) else
    (if v < 81061 then (.bank (.neg (.input ⟨89,true⟩)) (.neg (.xor (.input ⟨1132,true⟩) (.input ⟨90,true⟩))) (.input ⟨889,false⟩)) else
    (if v < 81063 then (.side true 10 0 2 10) else (.bank (.input ⟨122,false⟩) (.neg (.xor (.input ⟨1139,true⟩) (.input ⟨117,false⟩))) (.input ⟨1924,true⟩))))) else
    (if v < 81254 then
    (if v < 81205 then (.side true 10 1 2 10) else (.bank (.input ⟨122,false⟩) (.neg (.xor (.input ⟨1196,true⟩) (.input ⟨117,false⟩))) (.input ⟨1924,true⟩))) else
    (if v < 81255 then (.side true 10 1 2 15) else
    (if v < 81257 then (.xor (.input ⟨1196,true⟩) (.input ⟨115,true⟩)) else (.bank (.xor (.input ⟨1196,true⟩) (.input ⟨90,true⟩)) (.neg (.input ⟨95,true⟩)) (.input ⟨900,false⟩))))))

private def part24 (v : Nat) : E :=
  if v < 81489 then
    (if v < 81354 then
    (if v < 81263 then
    (if v < 81261 then (.conj (.xor (.input ⟨1194,true⟩) (.input ⟨1216,false⟩)) (.input ⟨1717,true⟩)) else (.xor (.input ⟨1196,true⟩) (.input ⟨116,true⟩))) else
    (if v < 81264 then (.bank (.xor (.input ⟨1196,true⟩) (.input ⟨90,true⟩)) (.input ⟨96,true⟩) (.input ⟨901,false⟩)) else (.conj (.xor (.input ⟨1195,true⟩) (.input ⟨1217,false⟩)) (.input ⟨1822,false⟩)))) else
    (if v < 81357 then
    (if v < 81355 then (.side true 11 0 1 10) else (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.neg (.input ⟨22,true⟩)) (.input ⟨294,true⟩))) else
    (if v < 81358 then (.side true 11 0 1 11) else
    (if v < 81488 then (.bank (.xor (.input ⟨1237,true⟩) (.input ⟨23,true⟩)) (.input ⟨24,true⟩) (.input ⟨300,false⟩)) else (.side true 11 0 2 9))))) else
    (if v < 81498 then
    (if v < 81494 then
    (if v < 81493 then (.xor (.input ⟨1244,true⟩) (.input ⟨105,false⟩)) else (.bank (.neg (.input ⟨111,false⟩)) (.neg (.xor (.input ⟨1244,true⟩) (.input ⟨122,false⟩))) (.input ⟨1919,false⟩))) else
    (if v < 81496 then (.conj (.xor (.input ⟨1239,true⟩) (.input ⟨1312,false⟩)) (.input ⟨1097,false⟩)) else
    (if v < 81497 then (.bank (.input ⟨117,false⟩) (.neg (.xor (.input ⟨1244,true⟩) (.input ⟨122,false⟩))) (.input ⟨1924,false⟩)) else (.side true 11 0 2 10)))) else
    (if v < 81501 then
    (if v < 81500 then (.bank (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) (.neg (.input ⟨22,true⟩)) (.input ⟨294,true⟩)) else (.side true 11 0 2 11)) else
    (if v < 81639 then (.bank (.xor (.input ⟨1244,true⟩) (.input ⟨23,true⟩)) (.input ⟨24,true⟩) (.input ⟨300,false⟩)) else
    (if v < 81680 then (.side true 11 1 2 10) else (.side true 11 1 2 15)))))

private def part25 (v : Nat) : E :=
  if v < 82081 then
    (if v < 81690 then
    (if v < 81684 then
    (if v < 81683 then (.xor (.input ⟨1301,true⟩) (.input ⟨120,true⟩)) else (.bank (.xor (.input ⟨1301,true⟩) (.input ⟨91,true⟩)) (.neg (.input ⟨95,true⟩)) (.input ⟨905,false⟩))) else
    (if v < 81687 then (.conj (.xor (.input ⟨1299,true⟩) (.input ⟨1321,false⟩)) (.input ⟨1718,true⟩)) else
    (if v < 81689 then (.xor (.input ⟨1301,true⟩) (.input ⟨121,true⟩)) else (.bank (.xor (.input ⟨1301,true⟩) (.input ⟨91,true⟩)) (.input ⟨96,true⟩) (.input ⟨906,false⟩))))) else
    (if v < 81938 then
    (if v < 81936 then (.conj (.xor (.input ⟨1300,true⟩) (.input ⟨1322,false⟩)) (.input ⟨1823,false⟩)) else (.side true 12 0 2 11)) else
    (if v < 82078 then (.bank (.neg (.input ⟨122,false⟩)) (.neg (.xor (.input ⟨1349,true⟩) (.input ⟨126,false⟩))) (.input ⟨1929,false⟩)) else
    (if v < 82080 then (.side true 12 1 2 11) else (.bank (.neg (.input ⟨122,false⟩)) (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.input ⟨1929,false⟩)))))) else
    (if v < 82521 then
    (if v < 82517 then
    (if v < 82083 then (.side true 12 1 2 12) else (.bank (.input ⟨129,false⟩) (.neg (.xor (.input ⟨1406,true⟩) (.input ⟨126,false⟩))) (.input ⟨1933,true⟩))) else
    (if v < 82518 then (.side true 13 1 2 12) else
    (if v < 82520 then (.bank (.xor (.input ⟨1511,true⟩) (.input ⟨93,true⟩)) (.neg (.input ⟨92,true⟩)) (.input ⟨907,true⟩)) else (.side true 13 1 2 13)))) else
    (if v < 82948 then
    (if v < 82947 then (.bank (.xor (.input ⟨1511,true⟩) (.input ⟨93,true⟩)) (.input ⟨94,true⟩) (.input ⟨911,false⟩)) else (.side true 14 1 2 12)) else
    (if v < 82949 then (.xor (.input ⟨1616,true⟩) (.input ⟨123,false⟩)) else
    (if v < 82955 then (.conj (.xor (.input ⟨1614,true⟩) (.input ⟨1636,false⟩)) (.input ⟨1346,true⟩)) else (.bank (.input ⟨129,false⟩) (.neg (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩))) (.input ⟨1936,false⟩))))))

private def part26 (v : Nat) : E :=
  if v < 83126 then
    (if v < 83117 then
    (if v < 82958 then
    (if v < 82957 then (.side true 14 1 2 13) else (.bank (.xor (.input ⟨1616,true⟩) (.input ⟨94,true⟩)) (.neg (.input ⟨93,true⟩)) (.input ⟨911,true⟩))) else
    (if v < 83116 then (.bank (.neg (.input ⟨129,false⟩)) (.neg (.xor (.input ⟨1616,true⟩) (.input ⟨131,false⟩))) (.input ⟨1936,false⟩)) else (.side true 15 0 2 0))) else
    (if v < 83120 then
    (if v < 83119 then (.xor (.input ⟨1664,true⟩) (.input ⟨12,false⟩)) else (.bank (.input ⟨14,false⟩) (.neg (.xor (.input ⟨1664,true⟩) (.input ⟨132,false⟩))) (.input ⟨1860,false⟩))) else
    (if v < 83121 then (.conj (.xor (.input ⟨1638,false⟩) (.input ⟨1651,false⟩)) (.input ⟨222,true⟩)) else
    (if v < 83125 then (.xor (.input ⟨1664,true⟩) (.input ⟨39,false⟩)) else (.bank (.input ⟨41,false⟩) (.neg (.xor (.input ⟨1664,true⟩) (.input ⟨132,false⟩))) (.input ⟨1872,false⟩)))))) else
    (if v < 83153 then
    (if v < 83147 then
    (if v < 83146 then (.conj (.xor (.input ⟨1652,true⟩) (.input ⟨1676,false⟩)) (.input ⟨404,true⟩)) else (.side true 15 0 2 4)) else
    (if v < 83151 then (.xor (.input ⟨1664,true⟩) (.input ⟨52,false⟩)) else
    (if v < 83152 then (.bank (.neg (.input ⟨54,false⟩)) (.neg (.xor (.input ⟨1664,true⟩) (.input ⟨132,false⟩))) (.input ⟨1883,false⟩)) else (.conj (.xor (.input ⟨1653,true⟩) (.input ⟨1687,false⟩)) (.input ⟨509,false⟩))))) else
    (if v < 83158 then
    (if v < 83157 then (.xor (.input ⟨1664,true⟩) (.input ⟨64,false⟩)) else (.bank (.input ⟨66,false⟩) (.neg (.xor (.input ⟨1664,true⟩) (.input ⟨132,false⟩))) (.input ⟨1893,false⟩))) else
    (if v < 83197 then (.conj (.xor (.input ⟨1654,true⟩) (.input ⟨1697,false⟩)) (.input ⟨614,true⟩)) else
    (if v < 83198 then (.side true 15 0 2 9) else (.xor (.input ⟨1664,true⟩) (.input ⟨109,false⟩))))))

private def part27 (v : Nat) : E :=
  if v < 83295 then
    (if v < 83223 then
    (if v < 83204 then
    (if v < 83203 then (.bank (.neg (.input ⟨111,false⟩)) (.neg (.xor (.input ⟨1664,true⟩) (.input ⟨132,false⟩))) (.input ⟨1923,false⟩)) else (.conj (.xor (.input ⟨1659,true⟩) (.input ⟨1732,false⟩)) (.input ⟨1111,false⟩))) else
    (if v < 83208 then (.xor (.input ⟨1664,true⟩) (.input ⟨115,false⟩)) else
    (if v < 83209 then (.bank (.input ⟨117,false⟩) (.neg (.xor (.input ⟨1664,true⟩) (.input ⟨132,false⟩))) (.input ⟨1928,false⟩)) else (.conj (.xor (.input ⟨1660,true⟩) (.input ⟨1736,false⟩)) (.input ⟨1216,true⟩))))) else
    (if v < 83228 then
    (if v < 83224 then (.side true 15 0 2 11) else (.xor (.input ⟨1664,true⟩) (.input ⟨120,false⟩))) else
    (if v < 83229 then (.bank (.neg (.input ⟨122,false⟩)) (.neg (.xor (.input ⟨1664,true⟩) (.input ⟨132,false⟩))) (.input ⟨1932,false⟩)) else
    (if v < 83294 then (.conj (.xor (.input ⟨1661,true⟩) (.input ⟨1739,false⟩)) (.input ⟨1321,false⟩)) else (.side true 15 1 2 4))))) else
    (if v < 83333 then
    (if v < 83300 then
    (if v < 83299 then (.xor (.input ⟨1721,true⟩) (.input ⟨52,false⟩)) else (.bank (.neg (.input ⟨54,false⟩)) (.neg (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) (.input ⟨1883,false⟩))) else
    (if v < 83331 then (.conj (.xor (.input ⟨1680,false⟩) (.input ⟨1687,false⟩)) (.input ⟨509,false⟩)) else
    (if v < 83332 then (.side true 15 1 2 8) else (.xor (.input ⟨1721,true⟩) (.input ⟨102,false⟩))))) else
    (if v < 83339 then
    (if v < 83338 then (.conj (.xor (.input ⟨1715,true⟩) (.input ⟨1727,false⟩)) (.input ⟨927,true⟩)) else (.xor (.input ⟨1721,true⟩) (.input ⟨109,false⟩))) else
    (if v < 83344 then (.conj (.xor (.input ⟨1716,true⟩) (.input ⟨1732,false⟩)) (.input ⟨1032,false⟩)) else
    (if v < 83345 then (.side true 15 1 2 9) else (.xor (.input ⟨1721,true⟩) (.input ⟨109,false⟩))))))

private def part28 (v : Nat) : E :=
  if v < 83428 then
    (if v < 83386 then
    (if v < 83383 then
    (if v < 83350 then (.bank (.neg (.input ⟨111,false⟩)) (.neg (.xor (.input ⟨1721,true⟩) (.input ⟨132,false⟩))) (.input ⟨1923,false⟩)) else (.conj (.xor (.input ⟨1716,true⟩) (.input ⟨1732,false⟩)) (.input ⟨1111,false⟩))) else
    (if v < 83384 then (.side true 15 1 2 12) else (.xor (.input ⟨1721,true⟩) (.input ⟨124,false⟩)))) else
    (if v < 83405 then
    (if v < 83387 then (.bank (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.neg (.input ⟨92,true⟩)) (.input ⟨909,true⟩)) else (.conj (.xor (.input ⟨1719,true⟩) (.input ⟨1741,false⟩)) (.input ⟨1404,true⟩))) else
    (if v < 83406 then (.side true 15 1 2 14) else
    (if v < 83427 then (.bank (.xor (.input ⟨1721,true⟩) (.input ⟨95,true⟩)) (.neg (.input ⟨94,true⟩)) (.input ⟨914,true⟩)) else (.side true 16 0 1 3))))) else
    (if v < 83436 then
    (if v < 83430 then
    (if v < 83429 then (.xor (.input ⟨1762,true⟩) (.input ⟨40,false⟩)) else (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.neg (.input ⟨15,true⟩)) (.input ⟨236,true⟩))) else
    (if v < 83434 then (.conj (.xor (.input ⟨1757,true⟩) (.input ⟨1774,false⟩)) (.input ⟨326,true⟩)) else
    (if v < 83435 then (.xor (.input ⟨1762,true⟩) (.input ⟨53,false⟩)) else (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨16,true⟩) (.input ⟨248,true⟩))))) else
    (if v < 83441 then
    (if v < 83440 then (.conj (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩)) (.input ⟨431,false⟩)) else (.side true 16 0 1 4)) else
    (if v < 83444 then (.xor (.input ⟨1762,true⟩) (.input ⟨53,false⟩)) else
    (if v < 83445 then (.bank (.neg (.input ⟨44,false⟩)) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨861,false⟩)) else (.conj (.xor (.input ⟨1758,true⟩) (.input ⟨1785,false⟩)) (.input ⟨464,true⟩))))))

private def part29 (v : Nat) : E :=
  if v < 83477 then
    (if v < 83457 then
    (if v < 83451 then
    (if v < 83450 then (.xor (.input ⟨1762,true⟩) (.input ⟨65,false⟩)) else (.bank (.input ⟨56,false⟩) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨871,false⟩))) else
    (if v < 83453 then (.conj (.xor (.input ⟨1759,true⟩) (.input ⟨1795,false⟩)) (.input ⟨569,false⟩)) else
    (if v < 83454 then (.side true 16 0 1 5) else (.xor (.input ⟨1762,true⟩) (.input ⟨65,false⟩))))) else
    (if v < 83460 then
    (if v < 83458 then (.bank (.neg (.input ⟨56,false⟩)) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨871,false⟩)) else (.conj (.xor (.input ⟨1759,true⟩) (.input ⟨1795,false⟩)) (.input ⟨569,true⟩))) else
    (if v < 83463 then (.xor (.input ⟨1762,true⟩) (.input ⟨76,false⟩)) else
    (if v < 83464 then (.bank (.input ⟨67,false⟩) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨880,false⟩)) else (.conj (.xor (.input ⟨1760,true⟩) (.input ⟨1804,false⟩)) (.input ⟨674,false⟩)))))) else
    (if v < 83485 then
    (if v < 83479 then
    (if v < 83478 then (.side true 16 0 1 8) else (.xor (.input ⟨1762,true⟩) (.input ⟨103,false⟩))) else
    (if v < 83480 then (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.neg (.input ⟨20,true⟩)) (.input ⟨286,true⟩)) else
    (if v < 83484 then (.conj (.xor (.input ⟨1763,true⟩) (.input ⟨1820,true⟩)) (.input ⟨928,true⟩)) else (.xor (.input ⟨1762,true⟩) (.input ⟨110,false⟩))))) else
    (if v < 83503 then
    (if v < 83486 then (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨21,true⟩) (.input ⟨293,true⟩)) else (.conj (.xor (.input ⟨1764,true⟩) (.input ⟨1821,true⟩)) (.input ⟨1033,false⟩))) else
    (if v < 83504 then (.side true 16 0 1 10) else
    (if v < 83505 then (.xor (.input ⟨1762,true⟩) (.input ⟨116,false⟩)) else (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.neg (.input ⟨22,true⟩)) (.input ⟨299,true⟩))))))

private def part30 (v : Nat) : E :=
  if v < 83521 then
    (if v < 83516 then
    (if v < 83511 then
    (if v < 83510 then (.conj (.xor (.input ⟨1765,true⟩) (.input ⟨1822,true⟩)) (.input ⟨1138,true⟩)) else (.xor (.input ⟨1762,true⟩) (.input ⟨121,false⟩))) else
    (if v < 83512 then (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨23,true⟩) (.input ⟨304,true⟩)) else (.conj (.xor (.input ⟨1766,true⟩) (.input ⟨1823,true⟩)) (.input ⟨1243,false⟩)))) else
    (if v < 83518 then
    (if v < 83517 then (.side true 16 0 1 11) else (.xor (.input ⟨1762,true⟩) (.input ⟨121,false⟩))) else
    (if v < 83519 then (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.neg (.input ⟨23,true⟩)) (.input ⟨304,true⟩)) else
    (if v < 83520 then (.conj (.xor (.input ⟨1766,true⟩) (.input ⟨1823,true⟩)) (.input ⟨1243,true⟩)) else (.bank (.neg (.input ⟨91,true⟩)) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨906,false⟩)))))) else
    (if v < 83555 then
    (if v < 83526 then
    (if v < 83523 then (.conj (.xor (.input ⟨1766,true⟩) (.input ⟨1823,true⟩)) (.input ⟨1300,true⟩)) else (.xor (.input ⟨1762,true⟩) (.input ⟨125,false⟩))) else
    (if v < 83527 then (.bank (.input ⟨92,true⟩) (.neg (.xor (.input ⟨1762,true⟩) (.input ⟨96,true⟩))) (.input ⟨910,false⟩)) else
    (if v < 83528 then (.conj (.xor (.input ⟨1767,true⟩) (.input ⟨1824,true⟩)) (.input ⟨1405,false⟩)) else (.conj (.xor (.input ⟨1767,true⟩) (.input ⟨1824,true⟩)) (.input ⟨1427,true⟩))))) else
    (if v < 83561 then
    (if v < 83556 then (.side true 16 0 1 14) else (.xor (.input ⟨1762,true⟩) (.input ⟨130,false⟩))) else
    (if v < 83562 then (.conj (.xor (.input ⟨1769,true⟩) (.input ⟨1826,true⟩)) (.input ⟨1637,false⟩)) else
    (if v < 83587 then (.bank (.xor (.input ⟨1762,true⟩) (.input ⟨28,true⟩)) (.input ⟨27,true⟩) (.input ⟨314,true⟩)) else (.side true 16 0 2 4)))))

private def part31 (v : Nat) : E :=
  if v < 83637 then
    (if v < 83611 then
    (if v < 83593 then
    (if v < 83592 then (.conj (.input ⟨1758,true⟩) (.input ⟨510,false⟩)) else (.bank (.neg (.input ⟨28,true⟩)) (.input ⟨17,true⟩) (.input ⟨259,true⟩))) else
    (if v < 83605 then (.conj (.input ⟨1759,true⟩) (.input ⟨536,false⟩)) else
    (if v < 83610 then (.side true 16 0 2 6) else (.bank (.neg (.input ⟨28,true⟩)) (.input ⟨19,true⟩) (.input ⟨278,true⟩))))) else
    (if v < 83632 then
    (if v < 83631 then (.conj (.input ⟨1761,true⟩) (.input ⟨746,false⟩)) else (.side true 16 0 2 10)) else
    (if v < 83633 then (.bank (.neg (.input ⟨28,true⟩)) (.neg (.input ⟨22,true⟩)) (.input ⟨299,true⟩)) else
    (if v < 83636 then (.conj (.input ⟨1765,true⟩) (.input ⟨1138,true⟩)) else (.bank (.neg (.input ⟨28,true⟩)) (.input ⟨23,true⟩) (.input ⟨304,true⟩)))))) else
    (if v < 83644 then
    (if v < 83640 then
    (if v < 83639 then (.conj (.input ⟨1766,true⟩) (.input ⟨1243,false⟩)) else (.conj (.input ⟨1766,true⟩) (.input ⟨1322,true⟩))) else
    (if v < 83641 then (.side true 16 0 2 11) else
    (if v < 83642 then (.bank (.neg (.input ⟨28,true⟩)) (.neg (.input ⟨23,true⟩)) (.input ⟨304,true⟩)) else (.conj (.input ⟨1766,true⟩) (.input ⟨1243,true⟩))))) else
    (if v < 83646 then
    (if v < 83645 then (.conj (.input ⟨1766,true⟩) (.input ⟨1322,false⟩)) else (.bank (.neg (.input ⟨28,true⟩)) (.input ⟨24,true⟩) (.input ⟨308,true⟩))) else
    (if v < 83647 then (.conj (.input ⟨1767,true⟩) (.input ⟨1348,false⟩)) else
    (if v < 83648 then (.conj (.input ⟨1767,true⟩) (.input ⟨1405,false⟩)) else (.conj (.input ⟨1767,true⟩) (.input ⟨1427,true⟩))))))

def signals (v : Nat) : E :=
  if v < 77318 then
    (if v < 74197 then
    (if v < 73717 then
    (if v < 69969 then
    (if v < 63899 then (part0 v) else (part1 v)) else
    (if v < 73696 then (part2 v) else (part3 v))) else
    (if v < 73770 then
    (if v < 73749 then (part4 v) else (part5 v)) else
    (if v < 73859 then (part6 v) else (part7 v)))) else
    (if v < 76334 then
    (if v < 74855 then
    (if v < 74416 then (part8 v) else (part9 v)) else
    (if v < 75483 then (part10 v) else (part11 v))) else
    (if v < 77087 then
    (if v < 76692 then (part12 v) else (part13 v)) else
    (if v < 77170 then (part14 v) else (part15 v))))) else
    (if v < 81258 then
    (if v < 78786 then
    (if v < 77730 then
    (if v < 77454 then (part16 v) else (part17 v)) else
    (if v < 77920 then (part18 v) else (part19 v))) else
    (if v < 80052 then
    (if v < 79623 then (part20 v) else (part21 v)) else
    (if v < 80828 then (part22 v) else (part23 v)))) else
    (if v < 83349 then
    (if v < 82956 then
    (if v < 81681 then (part24 v) else (part25 v)) else
    (if v < 83202 then (part26 v) else (part27 v))) else
    (if v < 83506 then
    (if v < 83447 then (part28 v) else (part29 v)) else
    (if v < 83591 then (part30 v) else (part31 v)))))

end Db666.ThetaT.LBatch.Q.ClawTable
