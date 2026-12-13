import Db666Verify.D2Intervals
import Db666Verify.D2Bands
import Db666Verify.Db666GlobalRefutation

/-!
# D2-01. Finite boundary of the cut v₁ → u → v₂

The eight stretches are supplied by the cut. Ranks on each bank follow
the path orientation. Corner ranks follow the clockwise rotation. Number
slots starting at the lower sector of u, i.e. stretches 5,6,7,0,1,2,3,4.
All six sizes may differ and any of them may be zero.
-/

namespace Db666.D2Boundary

open D2Intervals (Side)

structure Sizes where
  k1 : Nat
  k2 : Nat
  v1 : Nat
  v2 : Nat
  top : Nat
  bot : Nat

def Sizes.len (d : Sizes) : Nat :=
  d.bot + (2 * d.k1 + d.v1) + d.top + (2 * d.k2 + d.v2)

inductive End (k v : Nat) where
  | bank (i : Fin k) (left : Bool)
  | corner (i : Fin v)

inductive Port (d : Sizes) where
  | bot (i : Fin d.bot)
  | e1 (x : End d.k1 d.v1)
  | top (i : Fin d.top)
  | e2 (x : End d.k2 d.v2)

variable {k v : Nat} {d : Sizes}

/-- The first block reads right bank, corner, left bank. The second
reads left bank, corner, right bank. Right banks reverse the path order. -/
def End.index (s : Side) : End k v → Fin (2 * k + v)
  | .bank i left =>
    match s, left with
    | .e1, false => ⟨k - 1 - i.val, by omega⟩
    | .e1, true  => ⟨k + v + i.val, by omega⟩
    | .e2, true  => ⟨i.val, by omega⟩
    | .e2, false => ⟨2 * k + v - 1 - i.val, by omega⟩
  | .corner i => ⟨k + i.val, by omega⟩

def Port.slot : Port d → Fin d.len
  | .bot i => ⟨i.val, by unfold Sizes.len; omega⟩
  | .e1 x => ⟨d.bot + (x.index .e1).val, by unfold Sizes.len; omega⟩
  | .top i => ⟨d.bot + (2 * d.k1 + d.v1) + i.val, by unfold Sizes.len; omega⟩
  | .e2 x => ⟨d.bot + (2 * d.k1 + d.v1) + d.top + (x.index .e2).val,
      by unfold Sizes.len; omega⟩

def arc (x₁ : End d.k1 d.v1) (x₂ : End d.k2 d.v2) (q : Port d) : Bool :=
  cwStrictBetween d.len (Port.e1 (d := d) x₁).slot.val q.slot.val
    (Port.e2 (d := d) x₂).slot.val

/-! ## Every boundary slot has exactly one port -/

theorem End.index_injective (s : Side) {x y : End k v}
    (h : (x.index s).val = (y.index s).val) : x = y := by
  rcases x with ⟨i, _ | _⟩ | i <;> rcases y with ⟨j, _ | _⟩ | j <;> cases s <;>
    simp only [index] at h <;> first | omega | rw [show i = j by omega]

theorem End.index_surjective (s : Side) (i : Fin (2 * k + v)) :
    ∃ x : End k v, (x.index s).val = i.val := by
  by_cases h : i.val < k
  · cases s
    · exact ⟨.bank ⟨k - 1 - i.val, by omega⟩ false, by simp only [index]; omega⟩
    · exact ⟨.bank ⟨i.val, h⟩ true, rfl⟩
  by_cases h' : i.val < k + v
  · exact ⟨.corner ⟨i.val - k, by omega⟩, by simp only [index]; omega⟩
  cases s
  · exact ⟨.bank ⟨i.val - (k + v), by omega⟩ true, by simp only [index]; omega⟩
  · exact ⟨.bank ⟨2 * k + v - 1 - i.val, by omega⟩ false, by simp only [index]; omega⟩

theorem slot_injective {p q : Port d} (h : p.slot = q.slot) : p = q := by
  have heq := congrArg Fin.val h
  cases p <;> cases q <;> simp only [Port.slot] at heq
  all_goals first
    | omega
    | congr 1; omega
    | congr 1; apply End.index_injective .e1; omega
    | congr 1; apply End.index_injective .e2; omega

theorem slot_surjective (i : Fin d.len) :
    ∃ p : Port d, p.slot = i := by
  have hi := i.isLt
  unfold Sizes.len at hi
  by_cases hb : i.val < d.bot
  · exact ⟨.bot ⟨i.val, hb⟩, rfl⟩
  by_cases h₁ : i.val < d.bot + (2 * d.k1 + d.v1)
  · obtain ⟨x, hx⟩ := End.index_surjective (k := d.k1) (v := d.v1) .e1
      ⟨i.val - d.bot, by omega⟩
    exact ⟨.e1 x, Fin.ext (by simp only [Port.slot, hx]; omega)⟩
  by_cases ht : i.val < d.bot + (2 * d.k1 + d.v1) + d.top
  · exact ⟨.top ⟨i.val - (d.bot + (2 * d.k1 + d.v1)), by omega⟩,
      Fin.ext (by simp only [Port.slot]; omega)⟩
  obtain ⟨x, hx⟩ := End.index_surjective (k := d.k2) (v := d.v2) .e2
    ⟨i.val - (d.bot + (2 * d.k1 + d.v1) + d.top), by omega⟩
  exact ⟨.e2 x, Fin.ext (by simp only [Port.slot, hx]; omega)⟩

/-! ## Invariance under changes of origin -/

/-- Rebase a slot on the germ numbered zero after the rotation. -/
def rotate {n : Nat} (origin p : Fin n) : Fin n :=
  ⟨if origin.val ≤ p.val then p.val - origin.val else p.val + n - origin.val, by
    split <;> omega⟩

theorem rotate_val {n : Nat} (origin p : Fin n) :
    (rotate origin p).val = cwDist n origin.val p.val := by
  simp only [rotate, cwDist]
  split
  · rw [show p.val + n - origin.val = p.val - origin.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem cwDist_rotate {n : Nat} (origin p q : Fin n) :
    cwDist n (rotate origin p).val (rotate origin q).val = cwDist n p.val q.val := by
  rw [← rotate_val, ← rotate_val]
  simp only [rotate]
  grind

theorem cwStrictBetween_rotate {n : Nat} (origin p q r : Fin n) :
    cwStrictBetween n (rotate origin p).val (rotate origin q).val (rotate origin r).val =
      cwStrictBetween n p.val q.val r.val := by
  simp only [cwStrictBetween, cwDist_rotate]

/-! ## Comparison with the equally padded eight-stretch model -/

variable {n : Nat}

/-- n can be any common bound on bank and corner ranks. -/
def End.padded (x : End k v) (hk : k ≤ n) (hv : v ≤ n) : D2Intervals.Port n :=
  match x with
  | .bank i t => ⟨some t, i.castLE hk⟩
  | .corner i => ⟨none, i.castLE hv⟩

theorem End.index_lt_iff (s : Side) (x y : End k v) (hk : k ≤ n) (hv : v ≤ n) :
    (x.index s).val < (y.index s).val ↔
    (D2Intervals.position s (x.padded hk hv)).val <
      (D2Intervals.position s (y.padded hk hv)).val := by
  rcases x with ⟨i, _ | _⟩ | i <;> rcases y with ⟨j, _ | _⟩ | j <;> cases s <;>
    simp only [index, padded, D2Intervals.position, Fin.val_castLE] <;> omega

variable (x₁ : End d.k1 d.v1) (x₂ : End d.k2 d.v2)

/-- The endpoints lie in disjoint blocks, so no wrap occurs with this origin. -/
theorem arc_linear (q : Port d) :
    arc x₁ x₂ q = decide ((Port.e1 (d := d) x₁).slot.val < q.slot.val ∧
      q.slot.val < (Port.e2 (d := d) x₂).slot.val) := by
  exact KPortOrder.cwStrictBetween_of_lt _ q.slot _ (by simp only [Port.slot]; omega)

theorem arc_top (i : Fin d.top) : arc (d := d) x₁ x₂ (.top i) = true := by
  rw [arc_linear, decide_eq_true_eq]
  simp only [Port.slot]
  omega

theorem arc_bot (i : Fin d.bot) : arc (d := d) x₁ x₂ (.bot i) = false := by
  rw [arc_linear, decide_eq_false_iff_not]
  simp only [Port.slot]
  omega

theorem arc_e1 (q : End d.k1 d.v1)
    (hk₁ : d.k1 ≤ n) (hv₁ : d.v1 ≤ n) (hk₂ : d.k2 ≤ n) (hv₂ : d.v2 ≤ n) :
    arc (d := d) x₁ x₂ (.e1 q) =
      D2Intervals.inArc (x₁.padded hk₁ hv₁) (x₂.padded hk₂ hv₂) .e1 (q.padded hk₁ hv₁) := by
  rw [arc_linear, D2Intervals.inArc_eq_ordered]
  apply decide_eq_decide.mpr
  simp only [Port.slot, D2Intervals.endpoint]
  rw [← End.index_lt_iff]
  omega

theorem arc_e2 (q : End d.k2 d.v2)
    (hk₁ : d.k1 ≤ n) (hv₁ : d.v1 ≤ n) (hk₂ : d.k2 ≤ n) (hv₂ : d.v2 ≤ n) :
    arc (d := d) x₁ x₂ (.e2 q) =
      D2Intervals.inArc (x₁.padded hk₁ hv₁) (x₂.padded hk₂ hv₂) .e2 (q.padded hk₂ hv₂) := by
  rw [arc_linear, D2Intervals.inArc_eq_ordered]
  apply decide_eq_decide.mpr
  simp only [Port.slot, D2Intervals.endpoint]
  rw [← End.index_lt_iff]
  omega

/-! ## Compatibility with the original one-slot corner convention -/

/-- Each corner contributes one slot, even if it only marks a sector. -/
def legacy (k₁ k₂ : Nat) : Sizes := ⟨k₁, k₂, 1, 1, 1, 1⟩

theorem legacy_len (k₁ k₂ : Nat) :
    (legacy k₁ k₂).len = slit2BoundaryLen k₁ k₂ := by
  simp only [Sizes.len, legacy, slit2BoundaryLen]
  omega

/-- The legacy slots use **outward** ranks from u, with false for the
positive bank and true for the negative. Traversing v₁ → u reverses both the crossing order
and the left/right sides of e₁, hence its old + bank is the right
bank of the path. On e₂ only the Boolean naming convention changes. -/
def legacyBank (k₁ k₂ : Nat) (onE2 bank : Bool) :
    Fin (if onE2 then k₂ else k₁) → Port (legacy k₁ k₂) :=
  match onE2 with
  | false => fun i => .e1 (.bank i.rev bank)
  | true => fun i => .e2 (.bank i (!bank))

theorem legacyBank_slot (k₁ k₂ : Nat) (onE2 bank : Bool)
    (i : Fin (if onE2 then k₂ else k₁)) :
    Fin.cast (legacy_len k₁ k₂) (legacyBank k₁ k₂ onE2 bank i).slot =
      slit2BoundaryPos k₁ k₂ onE2 bank i := by
  apply Fin.ext
  change (legacyBank k₁ k₂ onE2 bank i).slot.val = (slit2BoundaryPos k₁ k₂ onE2 bank i).val
  cases onE2 <;> cases bank <;>
    simp [legacyBank, Port.slot, End.index, legacy, Fin.rev, slit2BoundaryPos] <;> omega

/-! ## Relating indices to the boundary produced by gluing the bands -/

variable {α : Type} (layout : D2Bands.Layout α)

def sizes : Sizes :=
  ⟨layout.e1.length, layout.e2.length, layout.v1.length, layout.v2.length,
    layout.top.length, layout.bot.length⟩

/-- Tag each exposed germ by its stretch, retaining the cyclic word order. -/
def word : List (Fin 8 × α) :=
  let segments := ((D2Bands.boundary layout).map D2Bands.strips).getD []
  segments.flatMap fun ⟨s, marks⟩ => marks.map (fun label => (s, label))

private def tagged (s : Fin 8) (xs : List α) : List (Fin 8 × α) :=
  xs.map fun label => (s, label)

private theorem word_eq :
    word layout = tagged 5 layout.bot ++ (tagged 6 layout.e1.reverse ++
      (tagged 7 layout.v1 ++ (tagged 0 layout.e1 ++ (tagged 1 layout.top ++
      (tagged 2 layout.e2 ++ (tagged 3 layout.v2 ++ tagged 4 layout.e2.reverse)))))) := by
  simp only [word, D2Bands.boundary_strips, Option.getD_some, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, tagged]

theorem word_length : (word layout).length = (sizes layout).len := by
  simp only [word_eq, tagged, List.length_append, List.length_map,
    List.length_reverse, sizes, Sizes.len]
  omega

/-- Read a port directly from the incident list or crossing list.
The same crossing appears twice with different stretch tags. -/
def mark : Port (sizes layout) → Fin 8 × α
  | .bot i => (5, layout.bot.get i)
  | .e1 (.bank i false) => (6, layout.e1.get i)
  | .e1 (.corner i) => (7, layout.v1.get i)
  | .e1 (.bank i true) => (0, layout.e1.get i)
  | .top i => (1, layout.top.get i)
  | .e2 (.bank i true) => (2, layout.e2.get i)
  | .e2 (.corner i) => (3, layout.v2.get i)
  | .e2 (.bank i false) => (4, layout.e2.get i)

private theorem get_by_rank {xs : List α} {i : Nat} {h : i < xs.length}
    {j : Fin xs.length} (e : i = j.val) : xs[i]'h = xs.get j := by
  subst i
  rfl

private theorem word_get? (p : Port (sizes layout)) :
    (word layout)[p.slot.val]? = some (mark layout p) := by
  rw [word_eq]
  rcases p with i | (⟨i, _ | _⟩ | i) | i | (⟨i, _ | _⟩ | i) <;>
    simp only [Port.slot, End.index, mark, sizes, tagged] <;>
    simp (disch := omega) only [List.getElem?_append, List.length_map, List.length_reverse,
      ite_eq_left, ite_eq_right, List.getElem?_map, List.getElem?_reverse, List.getElem?_eq_getElem,
      Option.map_some]
  all_goals first | rfl | congr 2; apply get_by_rank; omega

/-- The slots pick exactly the marked germs in the result of the four
seam gluings, including both copies of each crossing. -/
theorem word_get (p : Port (sizes layout)) :
    (word layout).get (Fin.cast (word_length layout).symm p.slot) = mark layout p := by
  obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp (word_get? layout p)
  exact h

/-! ## Uniform SAT reading, including both sectors of u -/

/-- The hub test is a constant. Other ports invoke the appropriate
helper, using the full circumference as a common bound on ranks. -/
inductive Probe (n : Nat) where
  | hub (top : Bool)
  | block (s : Side) (q : D2Intervals.Port n)

def pad₁ (d : Sizes) (x : End d.k1 d.v1) : D2Intervals.Port d.len :=
  x.padded (by unfold Sizes.len; omega) (by unfold Sizes.len; omega)

def pad₂ (d : Sizes) (x : End d.k2 d.v2) : D2Intervals.Port d.len :=
  x.padded (by unfold Sizes.len; omega) (by unfold Sizes.len; omega)

def Port.probe : Port d → Probe d.len
  | .bot _ => .hub false
  | .top _ => .hub true
  | .e1 q => .block .e1 (pad₁ d q)
  | .e2 q => .block .e2 (pad₂ d q)

def Probe.geometric (x y : D2Intervals.Port n) : Probe n → Bool
  | .hub b => b
  | .block s q => D2Intervals.inArc x y s q

theorem arc_probe (p : Port d) :
    arc x₁ x₂ p = p.probe.geometric (pad₁ d x₁) (pad₂ d x₂) := by
  cases p with
  | bot i => exact arc_bot (d := d) x₁ x₂ i
  | top i => exact arc_top (d := d) x₁ x₂ i
  | e1 q =>
    simp only [Port.probe, Probe.geometric, pad₁, pad₂]
    apply arc_e1
  | e2 q =>
    simp only [Port.probe, Probe.geometric, pad₁, pad₂]
    apply arc_e2

/-- Inputs to the two helpers. As in the encoder, order and fresh output
are used only for two different edges on banks. -/
structure Inputs where
  same : Bool
  a : Option Lit
  b : Option Lit
  order : Lit
  output : Lit

def Probe.emit (x y : D2Intervals.Port n) (t : Inputs) :
    Probe n → KSignedSum.Bit × CNF
  | .hub b => (.const b, [])
  | .block s q =>
    D2Intervals.query s t.same (D2Intervals.endpoint x y s).rank q.rank
      t.a t.b t.order t.output

def Probe.Faithful (fn : Assign) (x y : D2Intervals.Port n) (t : Inputs) :
    Probe n → Prop
  | .hub _ => True
  | .block s q =>
    let p := D2Intervals.endpoint x y s
    p.kind = t.a.map (Lit.eval fn) ∧ q.kind = t.b.map (Lit.eval fn) ∧
    D2Intervals.ValidBanks t.same p q ∧
    (t.a.isSome → t.b.isSome → t.same = false →
      t.order.eval fn = D2Intervals.ordered s p.rank.val q.rank.val)

theorem Probe.emit_iff (fn : Assign) (x y : D2Intervals.Port n) (t : Inputs)
    (p : Probe n) (h : p.Faithful fn x y t) :
    (p.emit x y t).2.eval fn = true ↔ (p.emit x y t).1.eval fn = p.geometric x y := by
  cases p with
  | hub b => simp [emit, geometric, KSignedSum.Bit.eval, CNF.eval]
  | block s q =>
    obtain ⟨hx, hq, hvalid, ho⟩ := h
    have he : D2Intervals.endpoint x y s =
        ⟨t.a.map (Lit.eval fn), (D2Intervals.endpoint x y s).rank⟩ := by rw [← hx]
    have hq' : D2Intervals.Port.mk (t.b.map (Lit.eval fn)) q.rank = q := by rw [← hq]
    have eq := D2Intervals.query_iff_inArc fn s t.same _ q.rank t.a t.b t.order t.output
      x y he (by rw [hq']; exact hvalid) ho
    rw [hq'] at eq
    exact eq

/-- Any numbering origin on the glued boundary gives exactly the bit
consumed by the signed equation when the helper clauses are satisfied.
This equivalence also constructs the right value for a new output. -/
theorem query_iff_rotated_arc (fn : Assign) (t : Inputs) (p : Port d) (origin : Fin d.len)
    (h : p.probe.Faithful fn (pad₁ d x₁) (pad₂ d x₂) t) :
    let result := p.probe.emit (pad₁ d x₁) (pad₂ d x₂) t
    result.2.eval fn = true ↔ result.1.eval fn =
      cwStrictBetween d.len (rotate origin (Port.e1 (d := d) x₁).slot).val
        (rotate origin p.slot).val (rotate origin (Port.e2 (d := d) x₂).slot).val := by
  rw [cwStrictBetween_rotate, ← arc, arc_probe]
  exact Probe.emit_iff fn _ _ t p.probe h

end Db666.D2Boundary
