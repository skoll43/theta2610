import KCache
import KStarUse

/-!
# K1. Comparator variables in the archived numbering

The two orientations have the same initial cursor on each cut. The
reflected rotation changes the order in which the six possible pole
comparisons are requested. A comparison needs its own variable exactly
when both operands are crossing edges.
-/

namespace Db666.KCompare

open Theta2610Encoder

/-- First unused variable before processing the stars of each cut edge. -/
def starBase (e : Edge) : Nat :=
  [1939, 4204, 6461, 8718, 11500, 14349, 17200, 20056, 22367,
    24616, 27398, 30257, 33114, 35973, 38834, 41697, 44567, 47442][e.val]'e.isLt

private def polePairs (mirror : Bool) : List (Label × Label) :=
  ([0,1] : List (Fin 17)).flatMap fun z =>
    match legs mirror z with
    | [p,x,q] => [key p q, key q x, key x p]
    | _ => []

/-- Keys in order of allocation. At a pole on the cut no incident edge
crosses the cut edge, so all three candidates are filtered out. -/
def starKeys (mirror : Bool) (e : Edge) : List (Label × Label) :=
  (polePairs mirror).filter fun k =>
    theta2610SimpleGraph.mustCross e k.1.1 && theta2610SimpleGraph.mustCross e k.2.1

/-- Only keys in `starKeys` allocate a variable. The unused default
for any other key is the first cursor after the star block. -/
def starID (mirror : Bool) (e : Edge) (k : Label × Label) : Nat :=
  starBase e + (starKeys mirror e).idxOf k

private theorem pair_coverage (m : Bool) (z : Fin 17) (hz : 3 ≤ (legs m z).length)
    (p : Label) (hp : p ∈ legs m z) (q : Label) (hq : q ∈ legs m z)
    (ne : p ≠ q) : key p q ∈ polePairs m := by
  have check : ∀ b : Bool, ∀ v : Fin 17, 3 ≤ (legs b v).length →
      ((legs b v).all fun i => (legs b v).all fun j =>
        decide (i ≠ j → key i j ∈ polePairs b)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (check m z hz) p hp) q hq) ne

theorem mem_starKeys {mirror : Bool} {e : Edge} {k : Label × Label}
    (h : Demand mirror (starUse mirror) e k) : k ∈ starKeys mirror e := by
  obtain ⟨p, q, ⟨z, _, len, hp, hq⟩, _, _, ne, needs, rfl⟩ := h
  obtain ⟨a, b, _⟩ := (needs_iff mirror e p q).mp needs
  refine List.mem_filter.mpr ⟨pair_coverage mirror z len p hp q hq ne, ?_⟩
  unfold key
  split <;> simp [a, b]

/-- The allocation list contains exactly the keys required by K1. -/
theorem starKeys_iff (mirror : Bool) (e : Edge) (k : Label × Label) :
    k ∈ starKeys mirror e ↔ Demand mirror (starUse mirror) e k := by
  refine ⟨fun hk => ?_, mem_starKeys⟩
  have check : ∀ m : Bool, ∀ f : Edge,
      ((starKeys m f).all fun l => decide
        (let z := l.1.2
         KStar.offCut theta2610SimpleGraph f z = true ∧
         3 ≤ (legs m z).length ∧ l.1 ∈ legs m z ∧ l.2 ∈ legs m z ∧
         touches l.1.1 l.1.2 = true ∧ touches f l.1.2 ≠ true ∧
         touches l.2.1 l.2.2 = true ∧ touches f l.2.2 ≠ true ∧
         l.1.1 ≠ l.2.1 ∧ key l.1 l.2 = l)) = true := by decide
  obtain ⟨off, len, hp, hq, a, b, c, d, ne, eq⟩ :=
    of_decide_eq_true (List.all_eq_true.mp (check mirror e) k hk)
  have cross : theta2610SimpleGraph.mustCross e k.1.1 = true ∧
      theta2610SimpleGraph.mustCross e k.2.1 = true := by
    rw [← Bool.and_eq_true]
    exact (List.mem_filter.mp hk).2
  exact ⟨k.1, k.2, ⟨k.1.2, off, len, hp, hq⟩,
    ⟨(touches_iff ..).mp a, mt (touches_iff ..).mpr b⟩,
    ⟨(touches_iff ..).mp c, mt (touches_iff ..).mpr d⟩,
    fun h => ne (congrArg Prod.fst h), (needs_iff ..).mpr ⟨cross.1, cross.2, ne⟩, eq⟩

theorem starKeys_nodup (mirror : Bool) (e : Edge) : (starKeys mirror e).Nodup := by
  have distinct : (polePairs mirror).Nodup := by cases mirror <;> decide
  exact List.Nodup.sublist List.filter_sublist distinct

theorem starKeys_count (mirror : Bool) :
    ((List.finRange 18).flatMap (starKeys mirror)).length = 78 := by
  cases mirror <;> decide

theorem starID_get (mirror : Bool) (e : Edge) (i : Nat) (hi : i < (starKeys mirror e).length) :
    starID mirror e (starKeys mirror e)[i] = starBase e + i := by
  rw [starID, (starKeys_nodup mirror e).idxOf_getElem i hi]

theorem starID_active (mirror : Bool) (e : Edge) (k : Label × Label) :
    starID mirror e k < starBase e + (starKeys mirror e).length ↔
      Demand mirror (starUse mirror) e k := by
  rw [starID, Nat.add_lt_add_iff_left, List.idxOf_lt_length_iff, starKeys_iff]

private theorem bases :
    ∀ e : Edge, 1939 ≤ starBase e ∧ starBase e + 6 < 49771 ∧
      ∀ f : Edge, e < f → starBase e + 6 < starBase f := by
  decide

theorem starID_bounds (mirror : Bool) (e : Edge) (k : Label × Label) :
    starBase e ≤ starID mirror e k ∧ starID mirror e k ≤ starBase e + 6 := by
  have size : (polePairs mirror).length = 6 := by cases mirror <;> decide
  have small : (starKeys mirror e).length ≤ 6 :=
    Nat.le_trans (List.length_filter_le _ (polePairs mirror)) (Nat.le_of_eq size)
  exact ⟨Nat.le_add_right .., Nat.add_le_add_left (Nat.le_trans List.idxOf_le_length small) _⟩

theorem starID_below (mirror : Bool) (e : Edge) (k : Label × Label) :
    starID mirror e k < 49771 :=
  Nat.lt_of_le_of_lt (starID_bounds mirror e k).2 (bases e).2.1

private theorem starID_lt {mirror : Bool} {e f : Edge} {k l : Label × Label} (lt : e < f) :
    starID mirror e k < starID mirror f l :=
  Nat.lt_of_le_of_lt (starID_bounds mirror e k).2
    (Nat.lt_of_lt_of_le ((bases e).2.2 f lt) (starID_bounds mirror f l).1)

theorem star_fresh (mirror : Bool) : Fresh mirror (starID mirror) (starUse mirror) := by
  refine ⟨fun e k _ => Nat.le_trans (bases e).1 (starID_bounds mirror e k).1, ?_⟩
  intro e k f l hk hl eq
  have ef : e = f := by
    rcases Nat.lt_trichotomy e.val f.val with lt | same | gt
    · exact (Nat.ne_of_lt (starID_lt (show e < f from lt)) eq).elim
    · exact Fin.ext same
    · exact (Nat.ne_of_lt (starID_lt (show f < e from gt)) eq.symm).elim
  subst f
  have same : (starKeys mirror e).idxOf k = (starKeys mirror e).idxOf l :=
    Nat.add_left_cancel eq
  have a := List.idxOf_lt_length_iff.mpr (mem_starKeys hk)
  have b := List.idxOf_lt_length_iff.mpr (mem_starKeys hl)
  exact ⟨rfl, (List.getElem_idxOf a).symm.trans (Eq.trans (by congr 1) (List.getElem_idxOf b))⟩

end Db666.KCompare
