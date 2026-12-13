import LInput

/-!
For larger certificates each input clause or RUP step is a single numeral.
The decoded literals, rows and hints are checked just like those in LShort.
No assumption on the encoder or its input is needed by the soundness proof.
-/

namespace Db666.ThetaT.LBatch.Packed

private def lits : Nat → Nat → Clause
  | 0, _ => []
  | n+1, k => ⟨(k / 2) % 131072, k % 2 == 1⟩ :: lits n (k / 262144)

private def hints : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, k => k % 65536 :: hints n (k / 65536)

/-- A 20-bit source index, an 8-bit length and the signed 18-bit literals. -/
def entry (n : Nat) : Nat × Clause :=
  (n % 1048576, lits (n / 1048576 % 256) (n / 268435456))

/-- The 16-bit local ID, the two lengths, the literals, then the 16-bit hints. -/
def step (n : Nat) : LratStep :=
  let len := n / 65536 % 256
  let hlen := n / 16777216 % 65536
  let payload := n / 1099511627776
  .addRup (n % 65536) (lits len payload) (hints hlen (payload >>> (18 * len)))

end Db666.ThetaT.LBatch.Packed
