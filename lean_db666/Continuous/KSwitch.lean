import KBranches
import KLoop

/-!
# K2. Two consecutive crossings have opposite signs

Order the two contacts on the first chord. Between them the second
chord and the return through the tube form a theta with the first.
The two end tripods have opposite turns, independently of the order
in which the second chord visits the contacts.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Edge} {r : ℝ}
variable {C : CrossBlocks D} {fn : Assign}

namespace KChord

variable (L M : KChord D e r)

variable (ex : ExactArcs T) (v : L.first.v ≠ M.first.v)
    (B : D.KAdapted e r) (keep : Agrees 1939 C.bandPrimary fn)
include ex v B keep

theorem event_interior {s : Bool × Bool} (h : L.active M fn s) :
    L.time M s ∈ Ioo (0 : I) 1 :=
  (L.directions_swap M B ex C (s := s) h.1 (L.at_times M ex v B keep h).2.2).1

private theorem ordered_switch {s u : Bool × Bool}
    (h : L.active M fn s) (k : L.active M fn u)
    (ij : L.firstTime M s < L.firstTime M u) (tu : L.time M s ≠ L.time M u)
    (clear : ∀ z ∈ Ioo (min (L.time M s) (L.time M u)) (max (L.time M s) (L.time M u)),
      M.path z ∉ range L.path) :
    L.positive M C s ≠ L.positive M C u := by
  obtain ⟨A⟩ := B.chart
  obtain ⟨pi,xi,yi⟩ := L.at_times M ex v B keep h
  obtain ⟨pj,xj,yj⟩ := L.at_times M ex v B keep k
  obtain ⟨hi,bi,fi⟩ := L.directions M B ex C (s := s) h.1 xi
  obtain ⟨hj,bj,fj⟩ := L.directions M B ex C (s := u) k.1 xj
  obtain ⟨_,bt,ft⟩ := L.directions_swap M B ex C (s := s) h.1 yi
  obtain ⟨_,bu,fu⟩ := L.directions_swap M B ex C (s := u) k.1 yj
  let g := M.path ∘ chordTime (L.time M s) (L.time M u)
  have cg : Continuous g := M.path_continuous.comp (chordTime_continuous ..)
  obtain ⟨w,TW,left,right⟩ := A.loop L.path_continuous (L.path_injective ex) L.path_exterior
    (by rw [L.path_start,L.first.level]) (by rw [L.path_end,L.last.level])
    hi.1 ij hj.2 cg (by simp [g,pi]) (by simp [g,pj]) (fun _ => M.path_exterior _)
    (fun _ hz => clear _ (chordTime_interior tu hz))
  obtain ⟨m,hm⟩ := exists_between (show (0 : I) < 1 from zero_lt_one)
  have mid : m ∈ Ioo (0 : I) 1 := hm
  let b := decide (L.time M s < L.time M u)
  have sg : StartsToward M.path (L.time M s) (L.time M u)
      (orientRay b (M.direction L C s.swap)) := by
    rcases lt_or_gt_of_ne tu with a|a
    · rw [show b = true from decide_eq_true a]; exact ft a
    · rw [show b = false from decide_eq_false a.not_gt]; exact bt a
  have ug : StartsToward M.path (L.time M u) (L.time M s)
      (orientRay (!b) (M.direction L C u.swap)) := by
    rcases lt_or_gt_of_ne tu with a|a
    · rw [show b = true from decide_eq_true a]; exact bu a
    · rw [show b = false from decide_eq_false a.not_gt]; exact fu a
  have start : 0 < (TW.start mid).turn ↔ L.positive M C s = !b :=
    ((TW.start mid).germ_turn ((fi ij).short_start ij.ne mid.1)
      (sg.short_start tu mid.1) (left mid (bi hi.1))).trans (L.event_cycle_rev M C h.1 b)
  have stop : 0 < (TW.finish mid).turn ↔ L.positive M C u = !b :=
    ((TW.finish mid).germ_turn ((bj ij).short_end ij.ne mid.2)
      (ug.short_end tu mid.2) (right mid (fj hj.2))).trans (L.event_cycle M C k.1 (!b))
  intro same
  rw [same,← stop,TW.opposite mid mid,neg_pos] at start
  exact (lt_or_gt_of_ne (TW.finish mid).turn_ne_zero).elim
    (fun a => lt_asymm a (start.mp a)) (fun a => lt_asymm a (start.mpr a))

theorem consecutive {s u : Bool × Bool} (h : L.active M fn s) (k : L.active M fn u)
    (lt : L.time M s < L.time M u)
    (clear : ∀ a, L.active M fn a → L.time M a ∉ Ioo (L.time M s) (L.time M u)) :
    (!L.positive M C s) = L.positive M C u := by
  have ne : L.firstTime M s ≠ L.firstTime M u := by
    intro eq
    apply lt.ne
    apply M.path_injective ex
    rw [← (L.at_times M ex v B keep h).1,← (L.at_times M ex v B keep k).1,eq]
  symm
  apply Bool.eq_not_of_ne
  rcases lt_or_gt_of_ne ne with ij|ij
  · apply Ne.symm
    apply L.ordered_switch M ex v B keep h k ij lt.ne
    rw [min_eq_left lt.le,max_eq_right lt.le]
    exact fun _ hz => L.gap M ex v B keep clear hz
  · apply L.ordered_switch M ex v B keep k h ij lt.ne'
    rw [min_eq_right lt.le,max_eq_left lt.le]
    exact fun _ hz => L.gap M ex v B keep clear hz

end KChord
end Db666.D2Geometry
