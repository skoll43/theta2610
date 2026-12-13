import D2PortLiterals
import D2SlotCycle

/-!
# D2-01. The 144 encoder positions of a metric band

The encoder starts its numbering at bank 6. Each of the eight slots
has room for eighteen ranks. At the two outer vertices the ranks come
from the clockwise corner lists. At the hub there is at most one exit
across the two sectors, so each sector uses only its first position.
-/

namespace Db666.D2Geometry.BandPortAt

open D2Incidence D2Corners ContinuousCrossingOrder Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {x y : BandPortAt D c r} {C : CrossBlocks D} {fn : Assign}

def cv₁ (T : TopologicalS2Thrackle S theta2610SimpleGraph) (c : Cut theta2610SimpleGraph)
    (f : Fin theta2610SimpleGraph.numEdges) : Fin 18 :=
  ⟨(cap₁ T c).idxOf f, List.idxOf_le_length.trans_lt ((theta_cv1_length T c).trans_lt (by decide))⟩

def cv₂ (T : TopologicalS2Thrackle S theta2610SimpleGraph) (c : Cut theta2610SimpleGraph)
    (f : Fin theta2610SimpleGraph.numEdges) : Fin 18 :=
  ⟨(cap₂ T c).idxOf f, List.idxOf_le_length.trans_lt ((theta_cv2_length T c).trans_lt (by decide))⟩

structure Position (C : CrossBlocks D) (fn : Assign) (x : BandPortAt D c r) (p : Fin 144) :
    Prop where
  first : x.Term c.v1 → p = D2Intervals.position .e1 ⟨none, cv₁ T c x.f⟩
  last : x.Term c.v2 → p = D2Intervals.position .e2 ⟨none, cv₂ T c x.f⟩
  hub : x.Term c.u → p = if x.f ∈ (sectors T c).1 then 54 else 126
  crossing : ∀ {e b}, ∀ X : x.Cross e b, p = X.event.position C fn b

theorem Position.top {p : Fin 144} (pos : Position C fn x p) (X : x.Term c.u)
    (h : x.f ∈ (sectors T c).1) : p = 54 := (pos.hub X).trans (ite_eq_left h)

theorem Position.bottom {p : Fin 144} (pos : Position C fn x p) (X : x.Term c.u)
    (h : x.f ∈ (sectors T c).2) : p = 126 := by
  have first := ((thetaRotations T).incident c.u c.e1).mpr ((c.ends1.incident _).mpr (.inl rfl))
  have last := ((thetaRotations T).incident c.u c.e2).mpr ((c.ends2.incident _).mpr (.inl rfl))
  exact (pos.hub X).trans (ite_eq_right (fun hi =>
    split_disjoint ((thetaRotations T).nodup _) first last c.distinct hi h))

private theorem exists_position (x : BandPortAt D c r) (C : CrossBlocks D)
    (fn : Assign) (exactArcs : ExactArcs T) : ∃ p, Position C fn x p := by
  by_cases first : x.Term c.v1
  · have zero := first.first exactArcs
    refine ⟨_, fun _ => rfl, fun last => ?_, fun hub => ?_, fun {_ _} X => ?_⟩
    · exact (zero_ne_one (zero.symm.trans (last.last exactArcs))).elim
    · exact (hubTime_pos.ne (zero.symm.trans (hub.hub exactArcs))).elim
    · exact ((X.interior exactArcs).1.ne' zero).elim
  by_cases last : x.Term c.v2
  · have one := last.last exactArcs
    refine ⟨_, fun h => (first h).elim, fun _ => rfl, fun hub => ?_, fun {_ _} X => ?_⟩
    · exact (hubTime_lt_one.ne ((hub.hub exactArcs).symm.trans one)).elim
    · exact ((X.interior exactArcs).2.1.ne one).elim
  by_cases hub : x.Term c.u
  · refine ⟨_, fun h => (first h).elim, fun h => (last h).elim, fun _ => rfl, fun {_ _} X => ?_⟩
    exact ((X.interior exactArcs).2.2 (hub.hub exactArcs)).elim
  obtain ⟨e, b, X⟩ := x.interior_case exactArcs (mt (x.first_iff exactArcs).mpr first)
    (mt (x.last_iff exactArcs).mpr last) (mt (x.hub_iff exactArcs).mpr hub)
  refine ⟨X.event.position C fn b, fun h => (first h).elim, fun h => (last h).elim,
    fun h => (hub h).elim, ?_⟩
  intro e' b' Y
  obtain rfl := X.arm_eq Y exactArcs rfl
  have same : b = b' := by
    have one := X.port
    have two := Y.port
    cases b <;> cases b' <;> simp at one two ⊢
    all_goals exact lt_asymm one two
  subst b'
  rfl

private theorem cross_block (c : Cut theta2610SimpleGraph)
    (e : Fin theta2610SimpleGraph.numEdges) (left : Bool) (i : Fin 18) :
    (D2Intervals.position (if e = c.e1 then .e1 else .e2) ⟨some left, i⟩).val / 18 =
      ((armBank c e left).val + 2) % 8 := by
  by_cases h : e = c.e1 <;> cases left <;> simp [armBank, D2Intervals.position, h] <;> omega

theorem Position.padded {p : Fin 144} (pos : Position C fn x p) (exactArcs : ExactArcs T) :
    (x.key fn).padded p := by
  unfold PortKey.padded
  rcases x.cases_at exactArcs with X | X | X | ⟨e, b, X⟩
  · rw [pos.first X, (X.key_first exactArcs fn).2.2]
    simp [D2Intervals.position]
  · rw [pos.last X, (X.key_last exactArcs fn).2.2]
    simp [D2Intervals.position]
    omega
  · rw [pos.hub X, (X.key_hub exactArcs fn).2]
    split <;> decide
  · rw [pos.crossing X, X.key_slot exactArcs]
    exact cross_block c e (X.side fn) (X.event.rank C)

private theorem slot_flags (k : PortKey) :
    (k.slot = 7 ↔ k.time = 0) ∧ (k.slot = 3 ↔ k.time = 1) ∧
    (k.slot = 1 ∨ k.slot = 5 ↔ k.time = hubTime) := by
  have lo := hubTime_pos
  have hi := hubTime_lt_one
  unfold PortKey.slot
  split_ifs <;> simp <;> grind

private theorem aligned (slot : (x.key fn).slot = (y.key fn).slot) :
    (x.i = 0 ↔ y.i = 0) ∧ (x.i = 1 ↔ y.i = 1) ∧ (x.i = hubTime ↔ y.i = hubTime) := by
  obtain ⟨a, b, d⟩ := slot_flags (x.key fn)
  obtain ⟨l, m, n⟩ := slot_flags (y.key fn)
  rw [slot] at a b d
  exact ⟨a.symm.trans l, b.symm.trans m, d.symm.trans n⟩

theorem Position.order {p : BandPortAt D c r → Fin 144} (pos : ∀ z, Position C fn z (p z))
    (B : D.DirectBand c r) (exactArcs : ExactArcs T)
    (stars : D.BandStars c (thetaRotations T) r) (keep : Agrees 1939 C.bandPrimary fn)
    (slot : (x.key fn).slot = (y.key fn).slot) :
    (x.key fn).lt (y.key fn) ↔ p x < p y := by
  by_cases same : x.point = y.point
  · obtain rfl := point_injective B exactArcs same
    exact iff_of_false (fun h => PortKey.lt_asymm h h) (lt_irrefl _)
  obtain ⟨first, last, hub⟩ := aligned slot
  rcases x.cases_at exactArcs with X | X | X | ⟨_, _, X⟩
  · have Y := (y.first_iff exactArcs).mpr (first.mp (X.first exactArcs))
    obtain ⟨ux, rx, _⟩ := X.key_first exactArcs fn
    obtain ⟨uy, ry, _⟩ := Y.key_first exactArcs fn
    rw [PortKey.lt_of_time_eq (show (x.key fn).time = (y.key fn).time from
      (X.first exactArcs).trans (Y.first exactArcs).symm), ux, uy, rx, ry,
      (pos x).first X, (pos y).first Y]
    simp [D2Intervals.position, cv₁]
  · have Y := (y.last_iff exactArcs).mpr (last.mp (X.last exactArcs))
    obtain ⟨ux, rx, _⟩ := X.key_last exactArcs fn
    obtain ⟨uy, ry, _⟩ := Y.key_last exactArcs fn
    rw [PortKey.lt_of_time_eq (show (x.key fn).time = (y.key fn).time from
      (X.last exactArcs).trans (Y.last exactArcs).symm), ux, uy, rx, ry,
      (pos x).last X, (pos y).last Y]
    simp [D2Intervals.position, cv₂]
  · have Y := (y.hub_iff exactArcs).mpr (hub.mp (X.hub exactArcs))
    exact (same (X.hub_eq Y stars)).elim
  · obtain ⟨lo, hi, mid⟩ := X.interior exactArcs
    obtain ⟨_, _, Y⟩ := y.interior_case exactArcs (mt first.mpr lo.ne')
      (mt last.mpr hi.ne) (mt hub.mpr mid)
    rw [(pos x).crossing X, (pos y).crossing Y]
    exact X.key_lt_iff_position Y exactArcs keep slot same

theorem positions (B : D.DirectBand c r) (exactArcs : ExactArcs T)
    (stars : D.BandStars c (thetaRotations T) r) (keep : Agrees 1939 C.bandPrimary fn) :
    ∃ p : BandPortAt D c r → Fin 144, (∀ x, Position C fn x (p x)) ∧
      (∀ x : BandPortAt D c r, (x.key fn).padded (p x)) ∧
      ∀ x y : BandPortAt D c r, (x.key fn).slot = (y.key fn).slot →
        ((x.key fn).lt (y.key fn) ↔ p x < p y) := by
  choose p pos using (fun x : BandPortAt D c r => exists_position x C fn exactArcs)
  exact ⟨p, pos, fun x => (pos x).padded exactArcs,
    fun _ _ => Position.order pos B exactArcs stars keep⟩

end Db666.D2Geometry.BandPortAt
