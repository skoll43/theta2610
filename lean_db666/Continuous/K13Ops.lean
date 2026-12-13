import K13Equation

/-! Primitive requests and guarded checks for a three-spoke cut. -/

namespace Db666.K13

inductive Op where
  | get (e : E)
  | fresh (e : E)
  | check (q : Equation)
  deriving DecidableEq, Repr

def Op.Holds (a : Assign) (s : Sides) : Op → Prop
  | .get _ | .fresh _ => True
  | .check q => q.Holds a s

end Db666.K13
