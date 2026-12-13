import Db666Verify.KSignedSum
import Db666Verify.RealEncoderCircuit

/-!
Three or four K2 contributions are split after the first two. An indicator
is allocated for each distinct candidate sum, in increasing order. The group
clauses force only the actual indicator. No exclusivity premise is needed.
-/

namespace Db666.KSignedSum

def total (a : Assign) (ts : List Term) : Int := (ts.map (Term.value a)).sum

def diff (a : Assign) (b₁ b₂ : Bit) : Int :=
  (↑(b₁.eval a).toNat : Int) - ↑(b₂.eval a).toNat

def candidates (ts : List Term) : List Int :=
  ((rows ts).map Prod.snd).eraseDups.mergeSort

theorem actual_mem (a : Assign) (ts : List Term) : total a ts ∈ candidates ts := by
  obtain ⟨g, hg, _⟩ := (row_iff a ts (total a ts)).mpr rfl
  rw [candidates, List.mem_mergeSort, List.mem_eraseDups]
  exact List.mem_map.mpr ⟨_, hg, rfl⟩

def index (first : Nat) (ts : List Term) (v : Int) : Nat :=
  first + (candidates ts).idxOf v

def next (first : Nat) (ts : List Term) : Nat := first + (candidates ts).length

theorem index_bounds {ts : List Term} {v : Int} (first : Nat)
    (hv : v ∈ candidates ts) : first ≤ index first ts v ∧ index first ts v < next first ts := by
  exact ⟨Nat.le_add_right .., Nat.add_lt_add_left (List.idxOf_lt_length_of_mem hv) _⟩

theorem index_inj {ts : List Term} {v w : Int} {first : Nat}
    (hv : v ∈ candidates ts) (hw : w ∈ candidates ts)
    (h : index first ts v = index first ts w) : v = w := by
  have he := Nat.add_left_cancel h
  have h₁ := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
  have h₂ := List.getElem_idxOf (List.idxOf_lt_length_of_mem hw)
  have he' := congrArg (fun i => (candidates ts)[i]?) he
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hv),
      List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hw), h₁, h₂] at he'
  exact Option.some.inj he'

def group (first : Nat) (ts : List Term) : CNF :=
  (rows ts).map fun (g, v) => g ++ [⟨index first ts v, true⟩]

theorem group_iff (a : Assign) (first : Nat) (ts : List Term) :
    (group first ts).eval a = true ↔ a (index first ts (total a ts)) = true := by
  simp only [group, CNF.eval, List.all_map, List.all_eq_true, Function.comp_apply]
  constructor
  · intro h
    obtain ⟨g, hg, hf⟩ := (row_iff a ts (total a ts)).mpr rfl
    have hc := h _ hg
    simp only [Clause.eval, List.any_append, List.any_cons, List.any_nil] at hc hf
    simpa [hf, Lit.eval] using hc
  · rintro h ⟨g, v⟩ hg
    by_cases hf : g.eval a = false
    · have he : v = total a ts := (row_iff a ts v).mp ⟨g, hg, hf⟩
      simp [Clause.eval, List.any_append, he, Lit.eval, h]
    · have htrue : g.any (Lit.eval a) = true := by simpa [Clause.eval] using hf
      simp only [Clause.eval, List.any_append, htrue, Bool.true_or]

def grouped (first : Nat) (l r : List Term) (b₁ b₂ : Bit) : CNF :=
  let second := next first l
  group first l ++ group second r ++
    (candidates l).flatMap fun u =>
      (candidates r).flatMap fun v =>
        rhs [⟨index first l u, false⟩, ⟨index second r v, false⟩] (u + v) b₁ b₂

theorem grouped_iff (a : Assign) (first : Nat) (l r : List Term) (b₁ b₂ : Bit) :
    (grouped first l r b₁ b₂).eval a = true ↔
    (a (index first l (total a l)) = true ∧
     a (index (next first l) r (total a r)) = true) ∧
    ∀ u ∈ candidates l, ∀ v ∈ candidates r,
      (a (index first l u) = true ∧ a (index (next first l) r v) = true) →
      diff a b₁ b₂ = u + v := by
  simp only [grouped, append_iff, group_iff, blocks_iff, rhs_iff]
  simp [Clause.eval, Lit.eval, diff]

/-- In the original encoder the caller supplies at most four terms. -/
def encode (first : Nat) (ts : List Term) (b₁ b₂ : Bit) : CNF :=
  if ts.length ≤ 2 then direct [] ts b₁ b₂
  else grouped first (ts.take 2) (ts.drop 2) b₁ b₂

theorem split_total (a : Assign) (ts : List Term) :
    total a (ts.take 2) + total a (ts.drop 2) = total a ts := by
  unfold total
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

theorem encode_sound (a : Assign) (first : Nat) (ts : List Term) (b₁ b₂ : Bit)
    (h : (encode first ts b₁ b₂).eval a = true) : total a ts = diff a b₁ b₂ := by
  unfold encode at h
  split at h
  · exact (direct_iff ..).mp h rfl
  · obtain ⟨hact, hpair⟩ := (grouped_iff ..).mp h
    exact (split_total a ts).symm.trans
      (hpair _ (actual_mem a _) _ (actual_mem a _) hact).symm

/-- Assign the two disjoint ranges of fresh indicators and preserve every
    other variable, even if it is above the ranges used in this block. -/
def setGroups (a : Assign) (first : Nat) (l r : List Term) : Assign :=
  fun i =>
    if i < first then a i
    else if i < next first l then i == index first l (total a l)
    else if i < next (next first l) r then i == index (next first l) r (total a r)
    else a i

theorem left_set (a : Assign) (first : Nat) (l r : List Term) {v : Int}
    (hv : v ∈ candidates l) :
    setGroups a first l r (index first l v) = true ↔ v = total a l := by
  have ⟨h₁, h₂⟩ := index_bounds first hv
  rw [setGroups, ite_eq_right (Nat.not_lt.mpr h₁), ite_eq_left h₂, beq_iff_eq]
  exact ⟨index_inj hv (actual_mem a _), fun h => by rw [h]⟩

theorem right_set (a : Assign) (first : Nat) (l r : List Term) {v : Int}
    (hv : v ∈ candidates r) :
    setGroups a first l r (index (next first l) r v) = true ↔ v = total a r := by
  have ⟨h₁, h₂⟩ := index_bounds (next first l) hv
  have h₀ : first ≤ next first l := Nat.le_add_right ..
  rw [setGroups, ite_eq_right (Nat.not_lt.mpr (Nat.le_trans h₀ h₁)),
    ite_eq_right (Nat.not_lt.mpr h₁), ite_eq_left h₂, beq_iff_eq]
  exact ⟨index_inj hv (actual_mem a _), fun h => by rw [h]⟩

def Bit.below (first : Nat) : Bit → Prop
  | .const _ => True
  | .lit l => l.var < first

def Term.below (first : Nat) (t : Term) : Prop :=
  t.pos.var < first ∧ ∀ l ∈ t.act, l.var < first

def Agrees (first : Nat) (a b : Assign) : Prop := ∀ i, i < first → b i = a i

theorem Bit.congr {first : Nat} {a b : Assign} (h : Agrees first a b)
    {x : Bit} (hx : x.below first) : x.eval b = x.eval a := by
  cases x with
  | const => rfl
  | lit l => simp only [Bit.eval, Lit.eval, h l.var hx]

theorem total_congr {first : Nat} {a b : Assign} (h : Agrees first a b)
    {ts : List Term} (ht : ∀ t ∈ ts, t.below first) : total b ts = total a ts := by
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro t hm
  obtain ⟨hp, ha⟩ := ht t hm
  have he : t.active b = t.active a := by
    unfold Term.active
    cases e : t.act with
    | none => rfl
    | some l => simp only [Lit.eval, h _ (ha l e)]
  simp only [Term.value, he, Lit.eval, h _ hp]
  rfl

def extend (a : Assign) (first : Nat) (ts : List Term) : Assign :=
  if ts.length ≤ 2 then a else setGroups a first (ts.take 2) (ts.drop 2)

theorem extend_agrees (a : Assign) (first : Nat) (ts : List Term) :
    Agrees first a (extend a first ts) := by
  intro i hi
  unfold extend
  split <;> simp [setGroups, hi]

theorem encode_complete (a : Assign) (first : Nat) (ts : List Term) (b₁ b₂ : Bit)
    (ht : ∀ t ∈ ts, t.below first) (h₁ : b₁.below first) (h₂ : b₂.below first)
    (he : total a ts = diff a b₁ b₂) :
    (encode first ts b₁ b₂).eval (extend a first ts) = true := by
  unfold encode extend
  split
  · exact (direct_iff ..).mpr (fun _ => he)
  · let l := ts.take 2
    let r := ts.drop 2
    have ha : Agrees first a (setGroups a first l r) := by
      intro i hi
      simp [setGroups, hi]
    have hl := total_congr ha (ts := l) (fun t hm => ht t (List.mem_of_mem_take hm))
    have hr := total_congr ha (ts := r) (fun t hm => ht t (List.mem_of_mem_drop hm))
    rw [grouped_iff, hl, hr]
    refine ⟨⟨(left_set a first l r (actual_mem a l)).mpr rfl,
      (right_set a first l r (actual_mem a r)).mpr rfl⟩, ?_⟩
    rintro u hu v hv ⟨hlu, hrv⟩
    rw [(left_set a first l r hu).mp hlu, (right_set a first l r hv).mp hrv,
      split_total, he]
    unfold diff
    rw [Bit.congr ha h₁, Bit.congr ha h₂]

/-- K-05. The signed equation is exactly the condition for extending a model
    of any previously emitted clauses. The forward construction is executable.
    The reverse implication permits arbitrary choices of the fresh variables. -/
theorem extension_iff (a : Assign) (first : Nat) (ts : List Term) (b₁ b₂ : Bit)
    (ht : ∀ t ∈ ts, t.below first) (h₁ : b₁.below first) (h₂ : b₂.below first)
    (base : CNF) (hb : ∀ c ∈ base, ∀ l ∈ c, l.var < first) (hm : base.eval a = true) :
    (∃ b, Agrees first a b ∧ (base ++ encode first ts b₁ b₂).eval b = true) ↔
      total a ts = diff a b₁ b₂ := by
  constructor
  · rintro ⟨b, hag, h⟩
    have he := encode_sound b first ts b₁ b₂ ((append_iff ..).mp h).2
    simpa only [total_congr hag ht, diff, Bit.congr hag h₁, Bit.congr hag h₂] using he
  · intro he
    have ha := extend_agrees a first ts
    refine ⟨_, ha, (append_iff ..).mpr ⟨?_, encode_complete a first ts b₁ b₂ ht h₁ h₂ he⟩⟩
    exact (EncoderCircuit.cnf_eval_congr _ a base
      (fun c hc l hl => ha _ (hb c hc l hl))).trans hm

#print axioms encode_sound
#print axioms encode_complete
#print axioms extension_iff

end Db666.KSignedSum
