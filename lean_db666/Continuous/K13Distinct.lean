import K13Legs
import K13ChordRead

/-!
# K₁,₃. Extremal leg contacts on the residual edges

A leg points from the first contact seen from the interior vertex back to
the vertex. A terminal contact on the opposite end of the edge is always
farther away. The leg uses the opposite bank from any chord that shares
its contact and its residual edge.
-/

namespace Db666.K13

open Theta2610Encoder D2Incidence KSignedSum

variable {p : Bool} {z : Vertex} {g f : Edge} {k : Arm} {l : Leg} {c : Chord}
variable {pat : Pattern} {a : Assign}

def Leg.Nearest (l : Leg) (P : Pattern) (p : Bool) : Prop :=
  ∀ k, k ≠ l.q.k →
    if l.eps then hitRank P p l.q.f k < hitRank P p l.q.f l.q.k
    else hitRank P p l.q.f l.q.k < hitRank P p l.q.f k

theorem incident_residual (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z) :
    isSpoke p g = false := by
  have tab : ∀ (u : Bool) (e : Edge),
      (interior u (KCompare.tail e) = true ∨ interior u (KCompare.head e) = true) →
        isSpoke u e = false := by decide
  rcases inc with rfl | rfl
  · exact tab p g (.inl hz)
  · exact tab p g (.inr hz)

/-- For a non-crossing spoke the contact must be at the opposite endpoint. -/
theorem opposite_tip (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (P : Pattern)
    (adj : theta2610SimpleGraph.mustCross g (spoke p k) ≠ true) :
    hitRank P p g k = if l.eps then 0 else 20 := by
  have hg := incident_residual hz inc
  have none : tipOf p z = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hz).2
  have not_both := mt (spoke_cross_iff hg k).mpr adj
  rw [hitRank, dite_eq_right adj, leg_eps mem]
  change z = KCompare.tail g ∨ z = KCompare.head g at inc
  by_cases he : KCompare.head g = z
  · have ht : tipOf p (KCompare.tail g) = some k := by
      by_contra hn
      exact not_both ⟨hn, by simp [he, none]⟩
    simp [he, ht]
  · have ht := inc.resolve_right (Ne.symm he)
    simp [he, ← ht, none]

private theorem legRank_cross_lt {d : Edge} (P : Pattern) (eps : Bool)
    (hf : theta2610SimpleGraph.mustCross g f = true)
    (hd : theta2610SimpleGraph.mustCross g d = true) :
    legRank P g eps f < legRank P g eps d ↔
      if eps then crossRank P hd < crossRank P hf else crossRank P hf < crossRank P hd := by
  rw [legRank_lt P eps hf hd]
  cases eps
  · exact D2Orientation.rank_iff P hf hd |>.trans Nat.add_lt_add_iff_right.symm
  · exact D2Orientation.rank_iff P hd hf |>.trans Nat.add_lt_add_iff_right.symm

theorem leg_nearest (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides) :
    (∀ e ∈ l.guard, e.eval a s = false) ↔ l.Nearest pat p := by
  have hi := leg_cross hz inc mem
  rw [leg_guard_iff hz inc mem keep s, Leg.Nearest, leg_f mem, hitRank_cross pat hi]
  constructor
  · intro h j ne
    by_cases hj : theta2610SimpleGraph.mustCross g (spoke p j) = true
    · rw [hitRank_cross pat hj]
      exact (legRank_cross_lt pat l.eps hi hj).mp (h j hj ne)
    · rw [opposite_tip hz inc mem pat hj]
      have bounds := crossRank_bounds pat hi
      split <;> omega
  · intro h j hj ne
    rw [legRank_cross_lt pat l.eps hi hj, ← hitRank_cross pat hj]
    exact h j ne

theorem leg_meets_iff (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides)
    (hf : theta2610SimpleGraph.mustCross g f = true) (ne : f ≠ spoke p l.q.k) :
    (l.meets p f).eval a s = true ↔
      StrictGap (hitRank pat p g l.q.k) (crossRank pat hf) (if l.eps then 20 else 0) := by
  have hi := leg_cross hz inc mem
  rw [leg_meets hz inc mem keep s hf ne, legRank_cross_lt pat l.eps hf hi,
    hitRank_cross pat hi, StrictGap]
  have bounds := crossRank_bounds pat hf
  split <;> omega

/-- An endpoint on the same spoke and edge departs in the opposite
direction, since all other contacts lie on the other side of this one. -/
private theorem endpoint_ne {x : Port} {j : Arm}
    (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides)
    (nearest : l.Nearest pat p) (valid : x.Valid p) (hx : x.f = f) (ne : j ≠ x.k)
    (bank : theta2610SimpleGraph.mustCross f (spoke p x.k) = true →
      x.bank.map (E.eval a s) = some (D2Intervals.queryBank
        (decide (hitRank pat p f x.k < hitRank pat p f j))
        (D2Orientation.along (outward p) (pat.sgn f (spoke p x.k))))) :
    x.spot p pat a s ≠ l.q.spot p pat a s := by
  intro eq
  obtain ⟨same, fg, bits⟩ :=
    (Port.spot_eq_iff pat a s valid (leg_valid hz inc mem)).mp eq
  have edge : f = g := hx.symm.trans (fg.trans (leg_f mem))
  have cross := leg_cross hz inc mem
  have first := nearest j (same ▸ ne)
  rw [leg_f mem] at first
  rw [edge, same] at bank
  rw [bank cross, leg_bank hz inc mem keep s, Option.some.injEq] at bits
  cases hd : l.eps
  · rw [hd, ite_eq_right (by decide)] at first
    simp [hd, first, D2Intervals.queryBank] at bits
  · rw [hd, ite_eq_left rfl] at first
    simp [hd, first.not_gt, D2Intervals.queryBank] at bits

theorem leg_distinct (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides)
    (cm : c ∈ chords p) (nearest : l.Nearest pat p) :
    c.x.spot p pat a s ≠ l.q.spot p pat a s ∧ l.q.spot p pat a s ≠ c.y.spot p pat a s := by
  obtain ⟨vx, vy⟩ := chord_valid cm
  have xy := (chord_lt cm).ne
  have rev : (!c.delta.eval a s) = decide (hitRank pat p c.f c.y.k < hitRank pat p c.f c.x.k) := by
    rw [chord_delta cm keep s, Bool.eq_iff_iff]
    have distinct := hitRank_ne pat (chord_not_spoke cm) xy
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  constructor
  · apply endpoint_ne hz inc mem keep s nearest vx (show c.x.f = c.f from rfl) xy.symm
    intro cross
    rw [chord_x_bank cm keep s cross, chord_delta cm keep s]
  · apply Ne.symm
    apply endpoint_ne hz inc mem keep s nearest vy (show c.y.f = c.f from chord_f cm) xy
    intro cross
    rw [chord_y_bank cm keep s cross, rev]

theorem leg_arc (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides)
    (cm : c ∈ chords p) (nearest : l.Nearest pat p) :
    (arc p c l.q).eval a s = inArc (c.x.spot p pat a s) (c.y.spot p pat a s)
      (l.q.spot p pat a s) := by
  obtain ⟨xq, qy⟩ := leg_distinct hz inc mem keep s cm nearest
  obtain ⟨vx, vy⟩ := chord_valid cm
  exact arc_eval keep (chord_lt cm) vx vy (leg_valid hz inc mem) xq qy

end Db666.K13
