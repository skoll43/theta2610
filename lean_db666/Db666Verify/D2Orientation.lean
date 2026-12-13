import Db666Verify.RealEncoderOrder
import Db666Verify.D2Intervals
import Db666Verify.KGroupedSum

/-!
D2-01 §6. Orient the cut path from v₁ through u to v₂. A true direction
bit represents +1 in `HybridTKEncoder._encode_disk2_cut`. Signs refer to
the residual edge first. Its own stored direction is kept throughout.
-/

namespace Db666.D2Orientation

open Theta2610Encoder KSignedSum

def forward {α : Type} [DecidableEq α] (stored path : α × α) : Bool :=
  decide (stored = path)

def sig1 (e : Edge) (v1 u : Fin 17) : Bool :=
  forward (theta2610SimpleGraph.endpoints e) (v1, u)

def sig2 (e : Edge) (u v2 : Fin 17) : Bool :=
  forward (theta2610SimpleGraph.endpoints e) (u, v2)

def sgnAlong (f e : Edge) (sig : Bool) : Lit :=
  if sig then signLiteral f e else (signLiteral f e).neg

def ordAlong (e : Edge) (sig : Bool) (f g : Edge) : Lit :=
  if sig then orderLiteral e f g else orderLiteral e g f

/-! ## Reversing a stored edge -/

def directed {α : Type} (s : α × α) (sig : Bool) : α × α :=
  if sig then s else s.swap

private theorem directed_eq {α : Type} [DecidableEq α] {s : α × α} {p q : α}
    (h : s = (p,q) ∨ s = (q,p)) : directed s (forward s (p,q)) = (p,q) := by
  unfold directed forward
  split
  · exact of_decide_eq_true (by assumption)
  · rename_i hn
    rw [h.resolve_left (fun he => hn (decide_eq_true he))]
    rfl

theorem path_directions {e₁ e₂ : Edge} {v₁ u v₂ : Fin 17}
    (h₁ : theta2610SimpleGraph.endpoints e₁ = (v₁, u) ∨
          theta2610SimpleGraph.endpoints e₁ = (u, v₁))
    (h₂ : theta2610SimpleGraph.endpoints e₂ = (u, v₂) ∨
          theta2610SimpleGraph.endpoints e₂ = (v₂, u)) :
    directed (theta2610SimpleGraph.endpoints e₁) (sig1 e₁ v₁ u) = (v₁, u) ∧
    directed (theta2610SimpleGraph.endpoints e₂) (sig2 e₂ u v₂) = (u, v₂) := by
  exact ⟨directed_eq h₁, directed_eq h₂⟩

/-- Transport a bank or strict comparison bit into the path orientation. -/
def along (sig bit : Bool) : Bool := if sig then bit else !bit

/-- Reversing the stored endpoints complements the stored crossing sign and
the strict comparison of any two distinct crossings. Both changes cancel
the corresponding change in `sig` for a fixed direction of travel. -/
theorem reverse_stored {α : Type} [DecidableEq α] {s path : α × α}
    (hne : s.1 ≠ s.2) (h : s = path ∨ s.swap = path) (bit : Bool) :
    along (forward s.swap path) (!bit) = along (forward s path) bit := by
  have hswap : s.swap ≠ s := fun e => hne (congrArg Prod.fst e.symm)
  rcases h with rfl | rfl <;> simp [along, forward, hswap, Ne.symm hswap]

/-! ## Crossing ranks obtained from the strict order of the pattern -/

variable {e f g : Edge} {P : Pattern} {a : Assign}

private def earlier (P : Pattern) (e f : Edge) : List Edge :=
  (independentEdges e).filter fun x => P.crossOrder e x f

/-- The number of predecessors is a zero-based position among the crossings
of e. Only edges crossing e can contribute, so unrelated comparison bits
of the pattern need no interpretation. -/
def rank (P : Pattern) (e f : Edge) (hf : theta2610SimpleGraph.mustCross e f = true) :
    Fin (independentEdges e).length :=
  ⟨(earlier P e f).length, by
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨f, (mem_independentEdges e f).mpr hf, Bool.eq_false_iff.mp (P.crossOrder_irrefl e f)⟩⟩

private theorem rank_strict (hf : theta2610SimpleGraph.mustCross e f = true)
    (hg : theta2610SimpleGraph.mustCross e g = true) (h : P.crossOrder e f g = true) :
    rank P e f hf < rank P e g hg := by
  have sub : (earlier P e g).filter (fun x => P.crossOrder e x f) = earlier P e f := by
    unfold earlier
    erw [List.filter_filter]
    apply List.filter_congr
    intro x hx
    have hx' := (mem_independentEdges e x).mp hx
    cases hxf : P.crossOrder e x f
    · rfl
    · exact P.crossOrder_trans e x f g hx' hf hg hxf h
  change (earlier P e f).length < (earlier P e g).length
  rw [← sub]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨f, List.mem_filter.mpr ⟨(mem_independentEdges e f).mpr hf, h⟩,
    Bool.eq_false_iff.mp (P.crossOrder_irrefl e f)⟩

theorem rank_iff (P : Pattern) (hf : theta2610SimpleGraph.mustCross e f = true)
    (hg : theta2610SimpleGraph.mustCross e g = true) :
    P.crossOrder e f g = true ↔ rank P e f hf < rank P e g hg := by
  refine ⟨rank_strict hf hg, fun h => ?_⟩
  have hne : f ≠ g := by
    intro heq
    subst g
    exact (Fin.lt_irrefl _) h
  rcases P.crossOrder_total e f g hf hg hne with hfg | hgf
  · exact hfg
  · exact False.elim (Fin.lt_asymm h (rank_strict hg hf hgf))

/-- Reverse inside the occupied range before padding to the common block
size 18 used by the interval comparisons. -/
def rankAlong (P : Pattern) (e : Edge) (sig : Bool) (f : Edge)
    (hf : theta2610SimpleGraph.mustCross e f = true) : Fin 18 :=
  let i := rank P e f hf
  (if sig then i else i.rev).castLE (by
    unfold independentEdges
    exact Nat.le_trans (List.length_filter_le _ _) (by simp))

theorem rankAlong_ne (P : Pattern) (sig : Bool)
    (hf : theta2610SimpleGraph.mustCross e f = true)
    (hg : theta2610SimpleGraph.mustCross e g = true) (hne : f ≠ g) :
    rankAlong P e sig f hf ≠ rankAlong P e sig g hg := by
  have h : rank P e f hf ≠ rank P e g hg := by
    rcases P.crossOrder_total e f g hf hg hne with hfg | hgf
    · exact Fin.ne_of_lt (rank_strict hf hg hfg)
    · exact Ne.symm (Fin.ne_of_lt (rank_strict hg hf hgf))
  intro heq
  apply h
  have heq' := congrArg Fin.val heq
  cases sig
  · exact Fin.rev_inj.mp (Fin.ext heq')
  · exact Fin.ext heq'

/-! ## Literal bounds and semantics in any extension of the primary assignment -/

theorem sign_bound (hf : theta2610SimpleGraph.mustCross e f = true) :
    (signLiteral f e).var < 1939 := by
  have hfe : theta2610SimpleGraph.mustCross f e = true :=
    (theta2610SimpleGraph.mustCross_symm f e).trans hf
  have hne : e.val ≠ f.val := by
    intro h
    have : e = f := Fin.ext h
    subst f
    exact Bool.noConfusion ((theta2610SimpleGraph.mustCross_irrefl e).symm.trans hf)
  unfold signLiteral
  split
  · exact (variable_bounded _ (signKey_mem f e hfe (by assumption))).2
  · exact (variable_bounded _ (signKey_mem e f hf (by omega))).2

theorem order_bound (hf : theta2610SimpleGraph.mustCross e f = true)
    (hg : theta2610SimpleGraph.mustCross e g = true) (hne : f ≠ g) :
    (orderLiteral e f g).var < 1939 := by
  have hval : f.val ≠ g.val := fun h => hne (Fin.ext h)
  unfold orderLiteral
  split
  · exact (variable_bounded _ (orderKey_mem e f g hf hg (by assumption))).2
  · exact (variable_bounded _ (orderKey_mem e g f hg hf (by omega))).2

theorem sgnAlong_eval (keep : Agrees 1939 (primaryAssign P) a) (sig : Bool)
    (hf : theta2610SimpleGraph.mustCross e f = true) :
    (sgnAlong f e sig).eval a = along sig (P.sgn f e) := by
  have hfe := (theta2610SimpleGraph.mustCross_symm f e).trans hf
  have hs : (signLiteral f e).eval a = P.sgn f e := by
    rw [← signLiteral_eval P f e hfe, Lit.eval, Lit.eval, keep _ (sign_bound hf)]
  cases sig <;> simp [sgnAlong, along, lit_eval_neg, hs]

theorem order_eval (keep : Agrees 1939 (primaryAssign P) a)
    (hf : theta2610SimpleGraph.mustCross e f = true)
    (hg : theta2610SimpleGraph.mustCross e g = true) (hne : f ≠ g) :
    (orderLiteral e f g).eval a = P.crossOrder e f g := by
  rw [← orderLiteral_eval P e f g hf hg hne, Lit.eval, Lit.eval,
    keep _ (order_bound hf hg hne)]

theorem ordAlong_eval (keep : Agrees 1939 (primaryAssign P) a) (sig : Bool)
    (hf : theta2610SimpleGraph.mustCross e f = true)
    (hg : theta2610SimpleGraph.mustCross e g = true) (hne : f ≠ g) :
    (ordAlong e sig f g).eval a = along sig (P.crossOrder e f g) := by
  cases sig
  · exact (order_eval keep hg hf (Ne.symm hne)).trans (P.crossOrder_swap e g f hg hf (Ne.symm hne))
  · exact order_eval keep hf hg hne

theorem ordAlong_rank (keep : Agrees 1939 (primaryAssign P) a) (sig : Bool)
    (hf : theta2610SimpleGraph.mustCross e f = true)
    (hg : theta2610SimpleGraph.mustCross e g = true) (hne : f ≠ g) :
    (ordAlong e sig f g).eval a =
      decide ((rankAlong P e sig f hf).val < (rankAlong P e sig g hg).val) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  cases sig
  · change (orderLiteral e g f).eval a = true ↔ (rank P e f hf).rev < (rank P e g hg).rev
    rw [order_eval keep hg hf (Ne.symm hne), Fin.rev_lt_rev, rank_iff P hg hf]
  · change (orderLiteral e f g).eval a = true ↔ rank P e f hf < rank P e g hg
    rw [order_eval keep hf hg hne, rank_iff P hf hg]

/-! ## Consumers of the two transported literals -/

open D2Intervals

/-- On a leg from the head, take the departure bank instead of the arrival
bank. The path reversal and the residual-edge endpoint are independent. -/
theorem queryBank_eval (keep : Agrees 1939 (primaryAssign P) a) (sig atHead : Bool)
    (hg : theta2610SimpleGraph.mustCross e g = true) :
    (if atHead then (sgnAlong g e sig).neg else sgnAlong g e sig).eval a =
      queryBank atHead (along sig (P.sgn g e)) := by
  cases atHead <;> simp [queryBank, lit_eval_neg, sgnAlong_eval keep sig hg]

/-- The e₂ comparison takes the query before the chord endpoint. -/
def intervalOrder (s : Side) (e : Edge) (sig : Bool) (f g : Edge) : Lit :=
  match s with
  | .e1 => ordAlong e sig f g
  | .e2 => ordAlong e sig g f

/-- The order premise and distinct-rank premise of D2-04 and D2-05 follow
from the pattern and the identities of the two crossing edges. -/
theorem bankClauses_iff (keep : Agrees 1939 (primaryAssign P) a) (s : Side) (sig : Bool)
    (hf : theta2610SimpleGraph.mustCross e f = true)
    (hg : theta2610SimpleGraph.mustCross e g = true) (hne : f ≠ g)
    (x₁ x₂ : Port 18) (left queryLeft z : Lit)
    (hx : endpoint x₁ x₂ s = ⟨some (left.eval a), rankAlong P e sig f hf⟩) :
    (bankCNF s left queryLeft (intervalOrder s e sig f g) z).eval a = true ↔
      z.eval a = inArc x₁ x₂ s ⟨some (queryLeft.eval a), rankAlong P e sig g hg⟩ := by
  apply bankCNF_iff_inArc a s _ _ _ _ x₁ x₂ _ _ hx (rankAlong_ne P sig hf hg hne)
  cases s
  · exact ordAlong_rank keep sig hf hg hne
  · exact ordAlong_rank keep sig hg hf (Ne.symm hne)

/-- A middle chord reads the *stored* order on f but the two signs use
the *path* directions. The order agreement below is the required link
from the two closed geometric intervals to the crossing pattern. -/
theorem mid_fields_iff {e₁ e₂ : Edge} {v₁ u v₂ : Fin 17} {c : D2Chord.Cut}
    (keep : Agrees 1939 (primaryAssign P) a) (hm : c.mode = .mid)
    (hf₁ : theta2610SimpleGraph.mustCross e₁ f = true)
    (hf₂ : theta2610SimpleGraph.mustCross e₂ f = true) (hne : e₁ ≠ e₂)
    (hpos : P.crossOrder f e₁ e₂ = decide (c.j1.pos < c.j2.pos)) (z₁ z₂ : Lit) :
    let o := orderLiteral f e₁ e₂
    let d₁ := sig1 e₁ v₁ u
    let d₂ := sig2 e₂ u v₂
    ((tseitinXor2 o (sgnAlong f e₁ d₁) z₁).eval a = true ∧
      (tseitinXor2 o (sgnAlong f e₂ d₂) z₂).eval a = true) ↔
      D2Chord.Fields.mk (some (z₁.eval a)) (some (z₂.neg.eval a)) (o.eval a) =
        c.gapFields (along d₁ (P.sgn f e₁)) (along d₂ (P.sgn f e₂)) := by
  have he₁ := (theta2610SimpleGraph.mustCross_symm f e₁).trans hf₁
  have he₂ := (theta2610SimpleGraph.mustCross_symm f e₂).trans hf₂
  have ho := (order_eval keep he₁ he₂ hne).trans hpos
  dsimp only
  rw [D2Chord.mid_fields_iff hm a _ _ _ _ _ ho,
    sgnAlong_eval keep _ hf₁, sgnAlong_eval keep _ hf₂]

end Db666.D2Orientation
