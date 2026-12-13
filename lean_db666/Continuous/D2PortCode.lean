import D2PortKey
import D2CrossPort
import D2TerminalPort

/-!
# Encoder coordinates for every port in the metric band

A key traverses the upper bank, the far endpoint, the lower bank in
reverse, and the initial endpoint. The two visits to the hub use the
actual split of the rotation. A crossing has one port on each bank.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {x y z : BandPortAt D c r} {C : CrossBlocks D} {fn : Assign}

namespace BandPortAt

theorem cases_at (x : BandPortAt D c r) (exactArcs : ExactArcs T) :
    x.Term c.v1 ∨ x.Term c.v2 ∨ x.Term c.u ∨ ∃ e b, x.Cross e b := by
  obtain ⟨k,mark⟩ := (x.fiber.classify exactArcs).exists
  cases k with
  | terminal v =>
    obtain ⟨path,inc,t,exit⟩ := mark
    have term : x.Term v := ⟨inc,t,exit⟩
    rcases path with rfl | rfl | rfl
    · exact .inr (.inr (.inl term))
    · exact .inl term
    · exact .inr (.inl term)
  | before e =>
    obtain ⟨⟨arm,hc,t⟩,lt,_⟩ := mark
    exact .inr (.inr (.inr ⟨e,false,arm,hc,t,lt⟩))
  | after e =>
    obtain ⟨⟨arm,hc,t⟩,lt,_⟩ := mark
    exact .inr (.inr (.inr ⟨e,true,arm,hc,t,lt⟩))

def cap₁ (T : TopologicalS2Thrackle S theta2610SimpleGraph) (c : Cut theta2610SimpleGraph) :=
  cornerListCW ((thetaRotations T).star c.v1) c.e1

def cap₂ (T : TopologicalS2Thrackle S theta2610SimpleGraph) (c : Cut theta2610SimpleGraph) :=
  cornerListCW ((thetaRotations T).star c.v2) c.e2

def sectors (T : TopologicalS2Thrackle S theta2610SimpleGraph) (c : Cut theta2610SimpleGraph) :=
  splitCornerU ((thetaRotations T).star c.u) c.e1 c.e2

/-- The only stored rank is for a corner with up to two residual exits.
Both sectors at the hub have at most one port in this graph. -/
noncomputable def key (fn : Assign) (x : BandPortAt D c r) : PortKey := by
  classical
  exact ⟨x.i,
    if x.i = 0 then false else if x.i = 1 then true
    else if x.i = hubTime then decide (x.f ∈ (sectors T c).1)
    else decide (∃ e b, ∃ X : x.Cross e b, X.side fn = true),
    if x.i = 0 then (cap₁ T c).idxOf x.f else if x.i = 1 then (cap₂ T c).idxOf x.f else 0⟩

theorem key_time (x : BandPortAt D c r) (fn : Assign) : (x.key fn).time = x.i := rfl

theorem key_valid (x : BandPortAt D c r) (fn : Assign) : (x.key fn).Valid := by
  constructor <;> intro h <;> rw [key_time] at h <;> simp [key,h]

theorem Term.key_first (X : x.Term c.v1) (exactArcs : ExactArcs T) (fn : Assign) :
    (x.key fn).upper = false ∧ (x.key fn).rank = (cap₁ T c).idxOf x.f ∧
      (x.key fn).slot = 7 := by
  simp [key, PortKey.slot, X.first exactArcs]

theorem Term.key_last (X : x.Term c.v2) (exactArcs : ExactArcs T) (fn : Assign) :
    (x.key fn).upper = true ∧ (x.key fn).rank = (cap₂ T c).idxOf x.f ∧
      (x.key fn).slot = 3 := by
  simp [key, PortKey.slot, X.last exactArcs]

theorem Term.key_hub (X : x.Term c.u) (exactArcs : ExactArcs T) (fn : Assign) :
    ((x.key fn).upper = true ↔ x.f ∈ (sectors T c).1) ∧
    (x.key fn).slot = (if x.f ∈ (sectors T c).1 then 1 else 5) := by
  simp [key, PortKey.slot, X.hub exactArcs,hubTime_pos.ne',hubTime_lt_one.ne]

variable {e e' : Edge} {b b' : Bool}

theorem Cross.interior (X : x.Cross e b) (exactArcs : ExactArcs T) :
    0 < x.i ∧ x.i < 1 ∧ x.i ≠ hubTime := by
  rcases X.location exactArcs with ⟨_,lo,hi⟩ | ⟨_,lo,hi⟩
  · exact ⟨lo,hi.trans hubTime_lt_one,hi.ne⟩
  · exact ⟨hubTime_pos.trans lo,hi,lo.ne'⟩

theorem Cross.key_side (X : x.Cross e b) (exactArcs : ExactArcs T) (fn : Assign) :
    (x.key fn).upper = X.side fn := by
  classical
  obtain ⟨pos,hi,mid⟩ := X.interior exactArcs
  rw [Bool.eq_iff_iff]
  simp only [key,ite_eq_right pos.ne',ite_eq_right hi.ne,ite_eq_right mid,decide_eq_true_eq]
  refine ⟨?_,fun h => ⟨e,b,X,h⟩⟩
  rintro ⟨a,d,Y,h⟩
  obtain rfl := Y.arm_eq X exactArcs rfl
  have same : d = b := by
    have hy := Y.port
    have hx := X.port
    cases d <;> cases b <;> simp_all
    all_goals exact (lt_asymm hx hy).elim
  subst d
  exact h

theorem Cross.key_slot (X : x.Cross e b) (exactArcs : ExactArcs T) (fn : Assign) :
    (x.key fn).slot = armBank c e (X.side fn) := by
  obtain ⟨pos,hi,mid⟩ := X.interior exactArcs
  rw [PortKey.slot,key_time,X.key_side exactArcs]
  rcases X.location exactArcs with ⟨rfl,_,lo⟩ | ⟨rfl,lo,_⟩
  · simp [pos.ne',hi.ne,lo,armBank]
  · simp [pos.ne',hi.ne,lo.not_gt,mid,armBank,c.distinct.symm]

theorem interior_case (x : BandPortAt D c r) (exactArcs : ExactArcs T)
    (h₀ : x.i ≠ 0) (h₁ : x.i ≠ 1) (hm : x.i ≠ hubTime) : ∃ e b, x.Cross e b := by
  rcases x.cases_at exactArcs with h|h|h|cross
  · exact (h₀ (h.first exactArcs)).elim
  · exact (h₁ (h.last exactArcs)).elim
  · exact (hm (h.hub exactArcs)).elim
  · exact cross

theorem key_injective (B : D.DirectBand c r) (exactArcs : ExactArcs T)
    (stars : D.BandStars c (thetaRotations T) r) (C : CrossBlocks D) (fn : Assign) :
    Function.Injective (key (D := D) (c := c) (r := r) fn) := by
  intro x y eq
  have time : x.i = y.i := congrArg PortKey.time eq
  have rank := congrArg PortKey.rank eq
  apply point_injective B exactArcs
  rcases x.cases_at exactArcs with X|X|X|⟨e,b,X⟩
  · have Y := (y.first_iff exactArcs).mpr (time.symm.trans (X.first exactArcs))
    rw [(X.key_first exactArcs fn).2.1,(Y.key_first exactArcs fn).2.1] at rank
    exact X.point_eq Y stars ((List.idxOf_inj
      (show x.f ∈ cap₁ T c from stars.cv1.mem_iff.mpr ⟨x.fiber.residual,X.inc⟩)).mp rank)
  · have Y := (y.last_iff exactArcs).mpr (time.symm.trans (X.last exactArcs))
    rw [(X.key_last exactArcs fn).2.1,(Y.key_last exactArcs fn).2.1] at rank
    exact X.point_eq Y stars ((List.idxOf_inj
      (show x.f ∈ cap₂ T c from stars.cv2.mem_iff.mpr ⟨x.fiber.residual,X.inc⟩)).mp rank)
  · exact X.hub_eq ((y.hub_iff exactArcs).mpr (time.symm.trans (X.hub exactArcs))) stars
  · by_contra ne
    obtain ⟨lo,hi,mid⟩ := X.interior exactArcs
    obtain ⟨_,_,Y⟩ := y.interior_case exactArcs (time.symm ▸ lo.ne')
      (time.symm ▸ hi.ne) (time.symm ▸ mid)
    have opp := (X.same Y exactArcs time ne C fn).2.2.2.1
    rw [← X.key_side exactArcs, ← Y.key_side exactArcs,eq] at opp
    simp at opp

end BandPortAt
end Db666.D2Geometry
