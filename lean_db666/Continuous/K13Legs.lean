import K13Base
import KCompare
import K13Ports

/-!
# K13. The unique leg from an interior vertex

The two-spoke case uses one signed order literal and reverses the
candidate order at the head. The three-spoke case visits indices in
increasing order at both ends, reversing both comparisons at the head.
All guard expressions must be false for the chosen leg.
-/

namespace Db666.K13

open Theta2610Encoder KSignedSum

def legTip (p : Bool) (g : Edge) : Option Arm :=
  match tipOf p (KCompare.tail g) with
  | some i => some i
  | none => tipOf p (KCompare.head g)

def legOrder (p : Bool) (g : Edge) (eps : Bool) : List Arm :=
  match legTip p g with
  | some i =>
    let (b, c) := others i
    if eps then [c, b] else [b, c]
  | none => [0, 1, 2]

def legGuard (p : Bool) (g : Edge) (eps : Bool) (k : Arm) : List E :=
  match legTip p g with
  | some i =>
    let (b, c) := others i
    let o := ord g (spoke p b) (spoke p c)
    [if k = (if eps then c else b) then o.neg else o]
  | none =>
    let (a, b) := others k
    let o := fun j => if eps then ord g (spoke p j) (spoke p k)
      else ord g (spoke p k) (spoke p j)
    [(o a).neg, (o b).neg]

def legAt (p : Bool) (g : Edge) (eps : Bool) (k : Arm) : Leg :=
  let bank := along p g k
  ⟨⟨k, g, some (if eps then bank.neg else bank)⟩, legGuard p g eps k, eps⟩

def legs (p : Bool) (z : Vertex) (g : Edge) : List Leg :=
  let eps := KCompare.head g == z
  (legOrder p g eps).map (legAt p g eps)

open D2Incidence

variable {p eps : Bool} {z : Vertex} {g f : Edge} {k j : Arm} {l : Leg}
variable {pat : Pattern} {a : Assign}

theorem legOrder_iff (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (eps : Bool) (k : Arm) :
    k ∈ legOrder p g eps ↔ theta2610SimpleGraph.mustCross g (spoke p k) = true := by
  have tab : ∀ (u : Bool) (e : Edge),
      (interior u (KCompare.tail e) = true ∨ interior u (KCompare.head e) = true) →
      ∀ d i, i ∈ legOrder u e d ↔ theta2610SimpleGraph.mustCross e (spoke u i) = true := by
    decide
  rcases inc with rfl | rfl
  · exact tab p g (.inl hz) eps k
  · exact tab p g (.inr hz) eps k

theorem leg_f (mem : l ∈ legs p z g) : l.q.f = g := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  rfl

theorem leg_eps (mem : l ∈ legs p z g) : l.eps = (KCompare.head g == z) := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  rfl

theorem leg_cross (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) : theta2610SimpleGraph.mustCross g (spoke p l.q.k) = true := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
  exact (legOrder_iff hz inc _ k).mp hk

theorem leg_valid (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) : l.q.Valid p := by
  have h := leg_cross hz inc mem
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
  exact (theta2610SimpleGraph.mustCross_symm (spoke p k) g).trans h

/-- Ordinal from the specified endpoint of g, reversing only the occupied ranks.
The default is irrelevant because guards compare only independent spokes. -/
def legRank (pat : Pattern) (g : Edge) (eps : Bool) (f : Edge) : Fin 18 :=
  if hc : theta2610SimpleGraph.mustCross g f = true then
    D2Orientation.rankAlong pat g (!eps) f hc
  else 0

theorem legRank_lt {d : Edge} (pat : Pattern) (eps : Bool)
    (hf : theta2610SimpleGraph.mustCross g f = true)
    (hd : theta2610SimpleGraph.mustCross g d = true) :
    legRank pat g eps f < legRank pat g eps d ↔
      (if eps then pat.crossOrder g d f else pat.crossOrder g f d) = true := by
  simp only [legRank, hf, hd, ↓reduceDIte]
  cases eps
  · exact (D2Orientation.rank_iff pat hf hd).symm
  · change (D2Orientation.rank pat g f hf).rev < (D2Orientation.rank pat g d hd).rev ↔ _
    rw [Fin.rev_lt_rev]
    exact (D2Orientation.rank_iff pat hd hf).symm

private theorem spoke_ne (p : Bool) (ne : k ≠ j) : spoke p k ≠ spoke p j := by
  revert p k j
  decide

theorem legRank_ne (pat : Pattern) (eps : Bool)
    (hk : theta2610SimpleGraph.mustCross g (spoke p k) = true)
    (hj : theta2610SimpleGraph.mustCross g (spoke p j) = true) (ne : k ≠ j) :
    legRank pat g eps (spoke p k) ≠ legRank pat g eps (spoke p j) := by
  simp only [legRank, hk, hj, ↓reduceDIte]
  exact D2Orientation.rankAlong_ne pat (!eps) hk hj (spoke_ne p ne)

theorem leg_bank (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides) :
    l.q.bank.map (E.eval a s) = some (D2Intervals.queryBank l.eps
      (D2Orientation.along (outward p) (pat.sgn g (spoke p l.q.k)))) := by
  have h := leg_cross hz inc mem
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
  have hs := D2Orientation.sgnAlong_eval keep (outward p)
    ((theta2610SimpleGraph.mustCross_symm (spoke p k) g).trans h)
  cases (KCompare.head g == z) <;>
    simp [legAt, along, E.eval, D2Intervals.queryBank, hs]

theorem leg_meets (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides)
    (hf : theta2610SimpleGraph.mustCross g f = true) (ne : f ≠ spoke p l.q.k) :
    (l.meets p f).eval a s = true ↔
      legRank pat g l.eps f < legRank pat g l.eps (spoke p l.q.k) := by
  have hk := leg_cross hz inc mem
  rw [legRank_lt pat _ hf hk, Leg.meets, leg_f mem]
  split
  · exact iff_of_eq (congrArg (· = true) (D2Orientation.order_eval keep hk hf ne.symm))
  · exact iff_of_eq (congrArg (· = true) (D2Orientation.order_eval keep hf hk ne))

private theorem others_cover (i : Arm) :
    i ≠ (others i).1 ∧ i ≠ (others i).2 ∧
      ∀ j, j ≠ i → j = (others i).1 ∨ j = (others i).2 := by
  revert i
  decide

private theorem legGuard_iff (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : k ∈ legOrder p g eps) (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides) :
    (∀ e ∈ legGuard p g eps k, e.eval a s = false) ↔
      ∀ j ∈ legOrder p g eps, j ≠ k →
        legRank pat g eps (spoke p k) < legRank pat g eps (spoke p j) := by
  have cross := fun j => (legOrder_iff hz inc eps j).mp
  cases tip : legTip p g with
  | some i =>
    have two : ∀ j, j ∈ legOrder p g eps ↔ j = (others i).1 ∨ j = (others i).2 := by
      intro j
      cases eps <;> simp [legOrder, tip, or_comm]
    have hb := cross _ ((two _).mpr (.inl rfl))
    have hc := cross _ ((two _).mpr (.inr rfl))
    have diff := (show ∀ i : Arm, (others i).1 ≠ (others i).2 from by decide) i
    have hbc := spoke_ne p diff
    have read := D2Orientation.order_eval keep hb hc hbc
    have rev := pat.crossOrder_swap g _ _ hc hb hbc.symm
    rcases (two k).mp mem with rfl | rfl <;> cases eps <;>
      simp [legGuard, legOrder, tip, diff, diff.symm, ord, E.eval, read,
        legRank_lt pat _ hb hc, legRank_lt pat _ hc hb, rev]
  | none =>
    have all : ∀ j, j ∈ legOrder p g eps := by
      simp only [legOrder, tip]
      decide
    have ha := cross _ (all (others k).1)
    have hb := cross _ (all (others k).2)
    have hk := cross _ mem
    have pair := others_cover k
    have each (R : Arm → Prop) : (∀ j ∈ legOrder p g eps, j ≠ k → R j) ↔
        R (others k).1 ∧ R (others k).2 := by
      constructor
      · exact fun h => ⟨h _ (all _) pair.1.symm, h _ (all _) pair.2.1.symm⟩
      · rintro ⟨x, y⟩ j _ ne
        rcases pair.2.2 j ne with rfl | rfl <;> assumption
    rw [each, legRank_lt pat eps hk ha, legRank_lt pat eps hk hb]
    have ka := spoke_ne p pair.1
    have kb := spoke_ne p pair.2.1
    cases eps
    · simp [legGuard, tip, ord, E.eval, D2Orientation.order_eval keep hk ha ka,
        D2Orientation.order_eval keep hk hb kb]
    · simp [legGuard, tip, ord, E.eval, D2Orientation.order_eval keep ha hk ka.symm,
        D2Orientation.order_eval keep hb hk kb.symm]

theorem leg_guard_iff (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides) :
    (∀ e ∈ l.guard, e.eval a s = false) ↔
      ∀ j, theta2610SimpleGraph.mustCross g (spoke p j) = true → j ≠ l.q.k →
        legRank pat g l.eps (spoke p l.q.k) < legRank pat g l.eps (spoke p j) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
  simpa only [legAt, legOrder_iff hz inc] using legGuard_iff hz inc hk keep s

/-- Every incident edge of an interior vertex contributes exactly one active leg. -/
theorem leg_unique (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides) :
    ∃! l ∈ legs p z g, ∀ e ∈ l.guard, e.eval a s = false := by
  let d := KCompare.head g == z
  let arms := (legOrder p g d).toFinset
  have nonempty : arms.Nonempty := by
    simp only [arms, Finset.Nonempty, List.mem_toFinset]
    cases t : legTip p g with
    | none => exact ⟨0, by simp [legOrder, t]⟩
    | some i => exact ⟨(others i).1, by cases d <;> simp [legOrder, t]⟩
  obtain ⟨k, hk, minimal⟩ := arms.exists_min_image
    (fun j => legRank pat g d (spoke p j)) nonempty
  have hm := List.mem_toFinset.mp hk
  have hc := (legOrder_iff hz inc d k).mp hm
  have mem : legAt p g d k ∈ legs p z g := List.mem_map.mpr ⟨k, hm, rfl⟩
  refine ⟨_, ⟨mem, (leg_guard_iff hz inc mem keep s).mpr ?_⟩, ?_⟩
  · intro j hj ne
    have mj := List.mem_toFinset.mpr ((legOrder_iff hz inc d j).mpr hj)
    exact lt_of_le_of_ne (minimal j mj) (legRank_ne pat d hc hj ne.symm)
  · rintro l ⟨ml, hl⟩
    have before := (leg_guard_iff hz inc ml keep s).mp hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ml
    by_cases same : k = j
    · rw [same]
    · exact (not_lt_of_ge (minimal j (List.mem_toFinset.mpr hj)) (before _ hc same)).elim

theorem legs_nodup (p : Bool) (z : Vertex) (g : Edge) : (legs p z g).Nodup := by
  have distinct : ∀ (u : Bool) (e : Edge) (d : Bool), (legOrder u e d).Nodup := by decide
  exact (distinct p g (KCompare.head g == z)).map
    (show Function.Injective (legAt p g (KCompare.head g == z)) from
      fun _ _ h => congrArg (fun v : Leg => v.q.k) h)

theorem leg_spot (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides) :
    l.q.spot p pat a s = ⟨l.q.k, .bank
      (portRank p pat l.q.k g ((theta2610SimpleGraph.mustCross_symm _ _).trans
        (leg_cross hz inc mem)))
      (D2Intervals.queryBank l.eps
        (D2Orientation.along (outward p) (pat.sgn g (spoke p l.q.k))))⟩ := by
  have h := (theta2610SimpleGraph.mustCross_symm _ _).trans (leg_cross hz inc mem)
  have hb := leg_bank hz inc mem keep s
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
  change theta2610SimpleGraph.mustCross (spoke p k) g = true at h
  simp only [legAt, Port.spot_bank _ _ _ _ h, Option.map_some, Option.some.injEq] at hb ⊢
  rw [hb]

end Db666.K13
