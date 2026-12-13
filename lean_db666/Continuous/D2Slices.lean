import D2Collar
import D2Proper
import D2Disk

/-!
D2-01. One terminal interval at the hub, or two disjoint closed
intervals labelled by the edges of the cut. The proper middle chord
runs in either direction along the stored parametrization.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

/-- The selected interval has one port for each side on which the
original edge extends past the contact. -/
structure Piece (f : I → ℝ) (r : ℝ) (t a b : I) : Prop where
  before : a ≤ t
  after : t ≤ b
  incoming : 0 < t → 0 < a ∧ a < t ∧ f a = r
  outgoing : t < 1 → t < b ∧ b < 1 ∧ f b = r
  inside : ∀ z ∈ Icc a b, f z ≤ r
  ports : ∀ z ∈ Icc a b, f z = r ↔ (z = a ∧ 0 < t) ∨ (z = b ∧ t < 1)

variable {f : I → ℝ} {r : ℝ} {a t b : I}

theorem Window.piece (j : Window f r a t b) (left : 0 < t → a < t)
    (right : t < 1 → t < b) : Piece f r t j.lo j.hi := by
  obtain ⟨ha, hl, hu, hb⟩ := j.bounds
  have sub : Icc j.lo j.hi ⊆ Icc a b := Icc_subset_Icc ha hb
  refine ⟨hl, hu, fun h => ?_, fun h => ?_, fun z hz => (j.inside z (sub hz)).mpr hz, ?_⟩
  · obtain ⟨e, u⟩ := j.left (left h)
    exact ⟨lt_of_le_of_lt unitInterval.nonneg' e, u⟩
  · obtain ⟨e, u, v⟩ := j.right (right h)
    exact ⟨e, u.trans_le unitInterval.le_one', v⟩
  · intro z hz
    rw [j.ports z (sub hz),
      show a < t ↔ 0 < t from ⟨lt_of_le_of_lt unitInterval.nonneg', left⟩,
      show t < b ↔ t < 1 from ⟨fun h => h.trans_le unitInterval.le_one', right⟩]

theorem Piece.strict (j : Piece f r t a b) {z : I} (hz : z ∈ Ioo a b) : f z < r := by
  have h := Ioo_subset_Icc_self hz
  refine (j.inside z h).lt_of_ne fun e => ?_
  exact ((j.ports z h).mp e).elim (fun p => hz.1.ne' p.1) (fun p => hz.2.ne p.1)

/-- A terminal contact leaves just one exit on the boundary. -/
theorem one_piece (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (zero : ∀ z, f z = 0 ↔ z = t) (rise : LocalRise f t) (terminal : t = 0 ∨ t = 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a b, Piece f r t a b ∧
      (∀ z, f z ≤ r ↔ z ∈ Icc a b) ∧
      ((t = 0 ∧ a = 0 ∧ 0 < b ∧ b < 1 ∧ ∀ z, f z = r ↔ z = b) ∨
       (t = 1 ∧ b = 1 ∧ 0 < a ∧ a < 1 ∧ ∀ z, f z = r ↔ z = a)) := by
  have part := window hf unitInterval.nonneg' unitInterval.le_one' ((zero t).mpr rfl)
    (fun z _ h => (hn z).lt_of_ne fun e => h ((zero z).mp e.symm)) rise
  filter_upwards [part] with r hr
  obtain ⟨j⟩ := hr
  have all (z : I) : z ∈ Icc (0 : I) 1 := ⟨unitInterval.nonneg', unitInterval.le_one'⟩
  refine ⟨_, _, j.piece id id, fun z => j.inside z (all z), ?_⟩
  rcases terminal with ht | ht
  · subst t
    obtain ⟨h, h', _⟩ := j.right zero_lt_one
    exact .inl ⟨rfl, le_antisymm j.bounds.2.1 unitInterval.nonneg', h, h',
      fun z => by simp [j.ports z (all z)]⟩
  · subst t
    obtain ⟨h, h', _⟩ := j.left zero_lt_one
    exact .inr ⟨rfl, le_antisymm unitInterval.le_one' j.bounds.2.2.1, h, h',
      fun z => by simp [j.ports z (all z)]⟩

structure Gap (f : I → ℝ) (r : ℝ) (b l : I) : Prop where
  lt : b < l
  exit : f b = r
  entry : f l = r
  outside : ∀ z ∈ Ioo b l, r < f z

/-- No extraneous components can occur, even if the rest of the edge
is very near the path. Positions x and y keep their original labels. -/
structure Two (f : I → ℝ) (r : ℝ) (x y a b l d : I) : Prop where
  first : Piece f r x a b
  second : Piece f r y l d
  sublevel : ∀ z, f z ≤ r ↔ z ∈ Icc a b ∪ Icc l d
  gap : Gap f r b l ∨ Gap f r d a

theorem Two.swap {l d x y : I} (h : Two f r x y a b l d) :
    Two f r y x l d a b :=
  ⟨h.second, h.first, fun z => by rw [union_comm, h.sublevel], h.gap.symm⟩

private theorem increasing_pair {x y : I} (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (zero : ∀ z, f z = 0 ↔ z = x ∨ z = y)
    (rx : LocalRise f x) (ry : LocalRise f y) (lt : x < y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a b l d, Two f r x y a b l d := by
  obtain ⟨m, xm, my⟩ := exists_between lt
  have h₁ := window hf unitInterval.nonneg' xm.le ((zero x).mpr (.inl rfl))
    (fun z h e => (hn z).lt_of_ne fun eq =>
      (h.2.trans_lt my).ne (((zero z).mp eq.symm).resolve_left e)) rx
  have h₂ := window hf my.le unitInterval.le_one' ((zero y).mpr (.inr rfl))
    (fun z h e => (hn z).lt_of_ne fun eq =>
      (xm.trans_le h.1).ne' (((zero z).mp eq.symm).resolve_right e)) ry
  filter_upwards [h₁, h₂] with r u v
  obtain ⟨j⟩ := u
  obtain ⟨k⟩ := v
  have pj := j.piece id (fun _ => xm)
  have pk := k.piece (fun _ => my) id
  obtain ⟨_, bm, eb⟩ := j.right xm
  obtain ⟨ml, _, el⟩ := k.left my
  have sub (z : I) : f z ≤ r ↔ z ∈ Icc j.lo j.hi ∪ Icc k.lo k.hi := by
    constructor
    · intro e
      rcases le_total z m with h | h
      · exact .inl ((j.inside z ⟨unitInterval.nonneg', h⟩).mp e)
      · exact .inr ((k.inside z ⟨h, unitInterval.le_one'⟩).mp e)
    · exact fun h => h.elim (pj.inside z) (pk.inside z)
  refine ⟨_, _, _, _, pj, pk, sub, .inl ⟨bm.trans ml, eb, el, ?_⟩⟩
  intro z hz
  exact lt_of_not_ge fun h => ((sub z).mp h).elim
    (fun e => hz.1.not_ge e.2) (fun e => hz.2.not_ge e.1)

theorem two_pieces {x y : I} (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (zero : ∀ z, f z = 0 ↔ z = x ∨ z = y)
    (rx : LocalRise f x) (ry : LocalRise f y) (ne : x ≠ y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a b l d, Two f r x y a b l d := by
  rcases lt_or_gt_of_ne ne with e | e
  · exact increasing_pair hf hn zero rx ry e
  filter_upwards [increasing_pair hf hn (fun z => (zero z).trans or_comm) ry rx e] with r h
  obtain ⟨_, _, _, _, h⟩ := h
  exact ⟨_, _, _, _, h.swap⟩

theorem Gap.proper {X : Type} [TopologicalSpace X] [T2Space X] {g : I → X} {h : X → ℝ}
    {l : I} (gap : Gap (h ∘ g) r b l) (hg : Continuous g) (inj : Function.Injective g)
    (hc : Continuous h) (pair : DiskPair h r) : ProperChord g {p | r ≤ h p} b l := by
  apply proper_chord hg inj (isClosed_le continuous_const hc) gap.lt
  · rw [pair.frontier_out]
    exact gap.exit
  · rw [pair.frontier_out]
    exact gap.entry
  · rw [pair.interior_out]
    exact gap.outside

end Db666.D2Geometry
