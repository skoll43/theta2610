import K13Distinct
import K13Reading

/-!
# K₁,₃. Endpoints of chord and leg intervals

The stored edge direction determines the outward parameter direction
for each of the two chord endpoints as well as the end of a leg.
The closed leg interval can share a contact with a chord on the same
edge, but contains no point of the open chord interval.
-/

namespace Db666.K13

open Theta2610Encoder D2Incidence KSignedSum

variable {p : Bool} {z : Vertex} {g f : Edge} {l : Leg} {c : Chord}
variable {pat : Pattern} {a : Assign}

theorem leg_bounds (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (P : Pattern) :
    hitRank P p g l.q.k ≠ (if l.eps then 20 else 0) ∧
    (hitRank P p g l.q.k < (if l.eps then 20 else 0) ↔ l.eps = true) := by
  have cross := leg_cross hz inc mem
  rw [hitRank_cross P cross]
  have bounds := crossRank_bounds P cross
  cases l.eps <;> simp <;> omega

private theorem nearest_le (mem : l ∈ legs p z g) (nearest : l.Nearest pat p) (k : Arm) :
    if l.eps then hitRank pat p g k ≤ hitRank pat p g l.q.k
    else hitRank pat p g l.q.k ≤ hitRank pat p g k := by
  by_cases same : k = l.q.k
  · simp [same]
  · have h := nearest k same
    rw [leg_f mem] at h
    split at h <;> simp [*, le_of_lt h]

theorem leg_no_hit (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (nearest : l.Nearest pat p) (k : Arm) :
    ¬ StrictGap (hitRank pat p g l.q.k) (hitRank pat p g k) (if l.eps then 20 else 0) := by
  have bounded := leg_bounds hz inc mem pat
  have atEnd := nearest_le mem nearest k
  unfold StrictGap
  cases dir : l.eps <;> simp [dir] at bounded atEnd <;> simp <;> omega

theorem leg_disjoint_gap (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (nearest : l.Nearest pat p) (_cm : c ∈ chords p) (eq : g = c.f)
    {t : Nat} (ht : t ∈ Set.uIcc (hitRank pat p g l.q.k) (if l.eps then 20 else 0)) :
    ¬ StrictGap (hitRank pat p c.f c.x.k) t (hitRank pat p c.f c.y.k) := by
  have bounds := leg_bounds hz inc mem pat
  have x := nearest_le mem nearest c.x.k
  have y := nearest_le mem nearest c.y.k
  rw [Set.mem_uIcc] at ht
  rw [← eq, StrictGap]
  cases dir : l.eps <;> simp [dir] at bounds x y ht <;> omega

theorem leg_disjoint (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (nearest : l.Nearest pat p) (cm : c ∈ chords p) (eq : g = c.f) :
    Disjoint (Set.uIcc (hitRank pat p g l.q.k) (if l.eps then 20 else 0))
      (Set.uIoo (hitRank pat p c.f c.x.k) (hitRank pat p c.f c.y.k)) := by
  refine Set.disjoint_left.mpr fun t ht inner => leg_disjoint_gap hz inc mem nearest cm eq ht ?_
  rw [Set.uIoo, Set.mem_Ioo] at inner
  unfold StrictGap
  omega

private theorem read_spot {x : Port} {s : Sides} {out : Bool}
    (edge : x.f = f)
    (kind : x.bank.isSome = theta2610SimpleGraph.mustCross f (spoke p x.k))
    (bank : theta2610SimpleGraph.mustCross f (spoke p x.k) = true →
      x.bank.map (E.eval a s) = some (D2Intervals.queryBank out
        (D2Orientation.along (outward p) (pat.sgn f (spoke p x.k))))) :
    x.spot p pat a s = contactSpot p pat f x.k out := by
  rcases x with ⟨k, e, b⟩
  change e = f at edge
  subst e
  cases b with
  | none =>
    change false = theta2610SimpleGraph.mustCross f (spoke p k) at kind
    have hn := (theta2610SimpleGraph.mustCross_symm (spoke p k) f).trans kind.symm
    exact (contactSpot_corner pat out (Bool.eq_false_iff.mp hn)).symm
  | some w =>
    change true = theta2610SimpleGraph.mustCross f (spoke p k) at kind
    have hc := (theta2610SimpleGraph.mustCross_symm (spoke p k) f).trans kind.symm
    have read := Option.some.inj (bank kind.symm)
    rw [Port.spot_bank _ _ _ _ hc, read]
    exact (contactSpot_bank pat out hc).symm

theorem chord_x_spot (cm : c ∈ chords p) (keep : Agrees 1939 (primaryAssign pat) a)
    (s : Sides) :
    c.x.spot p pat a s = contactSpot p pat c.f c.x.k
      (decide (hitRank pat p c.f c.x.k < hitRank pat p c.f c.y.k)) := by
  rw [← chord_delta cm keep s]
  exact read_spot rfl (chord_banks cm).1 (chord_x_bank cm keep s)

theorem chord_y_spot (cm : c ∈ chords p) (keep : Agrees 1939 (primaryAssign pat) a)
    (s : Sides) :
    c.y.spot p pat a s = contactSpot p pat c.f c.y.k
      (decide (hitRank pat p c.f c.y.k < hitRank pat p c.f c.x.k)) := by
  have rev : (!c.delta.eval a s) = decide (hitRank pat p c.f c.y.k < hitRank pat p c.f c.x.k) := by
    rw [chord_delta cm keep s, Bool.eq_iff_iff]
    have distinct := hitRank_ne pat (chord_not_spoke cm) (chord_lt cm).ne
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  rw [← rev]
  exact read_spot (chord_f cm) (chord_banks cm).2 (chord_y_bank cm keep s)

theorem nearest_spot (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides) :
    l.q.spot p pat a s = contactSpot p pat g l.q.k l.eps := by
  rw [leg_spot hz inc mem keep s]
  exact (contactSpot_bank pat l.eps
    ((theta2610SimpleGraph.mustCross_symm _ _).trans (leg_cross hz inc mem))).symm

end Db666.K13
