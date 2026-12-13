import K13Compile
import K13Program
import SphereLayout

/-!
# Joining the three-spoke cuts to order, K and D2

Start from the computed end of the existing prefix. At the second
pole the cache is empty and numbering continues without a gap.
-/

namespace Db666.K13

open KSignedSum EncoderCircuit

open D2Geometry

/-- Keep the kernel from normalizing thousands of requests when it
only needs the projection of the resulting block. The equality is
packaged with the executable value and checked at construction. -/
private opaque compiled (p : Bool) (first : Nat) :
    {b : Block // b = compile (program p) (Pool.start first)} := ⟨_,rfl⟩

def block (p : Bool) (first : Nat) : Block := (compiled p first).val

theorem block_eq (p : Bool) (first : Nat) :
    block p first = compile (program p) (Pool.start first) :=
  (compiled p first).property

def twoPoles (first : Nat) : Block :=
  let left := block false first
  let right := block true left.pool.next
  ⟨right.pool,left.cnf ++ right.cnf⟩

def added : CNF := (twoPoles SphereReduction.nextVar).cnf

def afterK13 : Nat := (twoPoles SphereReduction.nextVar).pool.next

def fullPrefix : CNF := archivedPrefix ++ added

end Db666.K13
