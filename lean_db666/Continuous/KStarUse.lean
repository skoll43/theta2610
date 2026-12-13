import KCompare

/-! The comparison queries needed at vertices of degree at least three. -/

namespace Db666.KCompare

open Theta2610Encoder

def starUse (mirror : Bool) (e : Edge) (p q : Label) : Prop :=
  ∃ z : Fin 17, KStar.offCut theta2610SimpleGraph e z = true ∧
    3 ≤ (legs mirror z).length ∧ p ∈ legs mirror z ∧ q ∈ legs mirror z

end Db666.KCompare
