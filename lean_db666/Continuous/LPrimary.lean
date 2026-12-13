import LClawId

/-!
# Signed primary literals for the local LRAT checks

Use the checked primary index in both orientations, including the
negative branch when the two arguments are reversed or equal.
-/

namespace Db666.ThetaT.LBatch

open Theta2610Encoder

def quickSign (e f : Edge) : Lit :=
  if e.val < f.val then ⟨fastId (.sign e f), true⟩
  else ⟨fastId (.sign f e), false⟩

def quickOrder (e f g : Edge) : Lit :=
  if f.val < g.val then ⟨fastId (.order e f g), true⟩
  else ⟨fastId (.order e g f), false⟩

theorem quickSign_eq (e f : Edge) : quickSign e f = signLiteral e f := by
  simp only [quickSign, signLiteral, positive, Lit.neg, fastId_eq, Bool.not_true]

theorem quickOrder_eq (e f g : Edge) : quickOrder e f g = orderLiteral e f g := by
  simp only [quickOrder, orderLiteral, positive, Lit.neg, fastId_eq, Bool.not_true]

end Db666.ThetaT.LBatch
