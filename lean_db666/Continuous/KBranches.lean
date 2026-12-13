import KTimes
import KDirections
import D2FlipTurn

/-!
# K2. Orientation and the branches of a crossing

For a pair of chords the sign uses both actual traversal directions.
Taking the opposite arm at either crossing reverses its contribution.
A free subarc from a crossing to a port produces an exterior tripod.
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


theorem StartsToward.restrict_time {f : I → Plane} {a b : I} {p : Plane}
    (d : StartsToward f a b p) {k : I → I}
    (ct : Continuous k) (inj : Function.Injective k) (start : k 0 = a)
    (within : ∀ t, k t ∈ uIcc a b) : StartsToward (f ∘ k) 0 1 p := by
  have cont : Tendsto k (𝓝 0) (𝓝 a) := start ▸ ct.tendsto 0
  filter_upwards [cont.eventually d] with t h _ ne
  simp only [Function.comp_apply,start]
  exact h (within t) (fun eq => ne (inj (eq.trans start.symm)))

theorem StartsToward.on_segment {f : I → Plane} {a b : I} {p : Plane}
    (d : StartsToward f a b p) (ne : a ≠ b) :
    StartsToward (f ∘ chordTime a b) 0 1 p :=
  d.restrict_time (chordTime_continuous a b) (chordTime_injective ne)
    (chordTime_zero a b) (chordTime_mem a b)

theorem StartsToward.short_start {f : I → Plane} {a b s : I} {p : Plane}
    (d : StartsToward f a b p) (ne : a ≠ b) (pos : 0 < s) :
    StartsToward ((f ∘ chordTime a b) ∘ chordTime 0 s) 0 1 p :=
  d.restrict_time ((chordTime_continuous a b).comp (chordTime_continuous 0 s))
    ((chordTime_injective ne).comp (chordTime_injective pos.ne))
    (by simp) (fun _ => chordTime_mem a b _)

theorem StartsToward.short_end {f : I → Plane} {a b s : I} {p : Plane}
    (d : StartsToward f b a p) (ne : a ≠ b) (lt : s < 1) :
    StartsToward ((f ∘ chordTime a b) ∘ chordTime 1 s) 0 1 p :=
  d.restrict_time ((chordTime_continuous a b).comp (chordTime_continuous 1 s))
    ((chordTime_injective ne).comp (chordTime_injective lt.ne'))
    (by simp) (fun _ => (uIcc_comm a b) ▸ chordTime_mem a b _)

theorem branch_tripod {f g : I → Plane} {i t u : I}
    (cf : Continuous f) (cg : Continuous g) (inj : Function.Injective f)
    (hi : i ∈ Ioo (0 : I) 1) (tu : t ≠ u) (hit : f i = g t)
    (only : ∀ a ∈ uIcc t u, g a ∈ range f → a = t) :
    Tripod (f ∘ chordTime i 0) (g ∘ chordTime t u) (f ∘ chordTime i 1) := by
  have back := (chordTime_anti i 0).mpr hi.1
  have next := (chordTime_mono i 1).mpr hi.2
  have fork (j : I) (ne : i ≠ j) : Fork (f ∘ chordTime i j) (g ∘ chordTime t u) := by
    refine ⟨by simp [hit], fun a b eq => ?_⟩
    have same := only _ (chordTime_mem t u b) ⟨_,eq⟩
    have z := chordTime_injective tu (same.trans (chordTime_zero t u).symm)
    simp only [Function.comp_apply,same,← hit] at eq
    exact ⟨chordTime_injective ne ((inj eq).trans (chordTime_zero i j).symm),z⟩
  have right := fork 1 hi.2.ne
  refine ⟨cf.comp (chordTime_continuous _ _),cg.comp (chordTime_continuous _ _),
    cf.comp (chordTime_continuous _ _),fork 0 hi.1.ne',
    ⟨right.1.symm,fun a b eq => (right.2 b a eq.symm).symm⟩,by simp,?_⟩
  intro a b eq
  have same : chordTime i 1 a = chordTime i 0 b := inj eq
  have lo : i ≤ chordTime i 1 a :=
    (chordTime_zero i 1).symm.le.trans (next.monotone unitInterval.nonneg')
  have high : chordTime i 0 b ≤ i :=
    (back.antitone unitInterval.nonneg').trans (chordTime_zero i 0).le
  have h := le_antisymm (same.le.trans high) lo
  exact ⟨next.injective (h.trans (chordTime_zero i 1).symm),
    back.injective ((same.symm.trans h).trans (chordTime_zero i 0).symm)⟩

namespace KChord

open D2Pair (sign)

variable (L M : KChord D e r) (C : CrossBlocks D)

noncomputable def positive (s : Bool × Bool) : Bool :=
  !(L.along s.1 != M.along s.2) == C.frames.sign (L.pick s.1).f (M.pick s.2).f

theorem corrected_sign (s : Bool × Bool) :
    sign (L.positive M C s) = sign (L.along s.1) * sign (M.along s.2) *
      sign (C.frames.sign (L.pick s.1).f (M.pick s.2).f) := by
  unfold positive
  cases L.along s.1 <;> cases M.along s.2 <;>
    cases C.frames.sign (L.pick s.1).f (M.pick s.2).f <;> rfl

theorem event_cycle {s : Bool × Bool}
    (hc : theta2610SimpleGraph.mustCross (L.pick s.1).f (M.pick s.2).f = true) (b : Bool) :
    CycleCW (-(L.direction M C s)) (orientRay b (M.direction L C s.swap))
      (L.direction M C s) ↔ L.positive M C s = b := by
  have h := C.cycle_sign hc (L.along s.1) (M.along s.2) b
  rw [← L.corrected_sign M C s] at h
  refine h.trans ?_
  cases L.positive M C s <;> cases b <;> decide

theorem event_cycle_rev {s : Bool × Bool}
    (hc : theta2610SimpleGraph.mustCross (L.pick s.1).f (M.pick s.2).f = true) (b : Bool) :
    CycleCW (L.direction M C s) (orientRay b (M.direction L C s.swap))
      (-(L.direction M C s)) ↔ L.positive M C s = !b := by
  rw [← L.event_cycle M C hc (!b)]
  generalize L.direction M C s = u
  generalize M.direction L C s.swap = w
  have neg (u w : Plane) : det (-u) w = det u (-w) := by simp [det]
  have aux (u w : Plane) : CycleCW u w (-u) ↔ CycleCW (-u) (-w) u := by
    have h := cycle_opposite_iff (-u) w
    rw [neg_neg,neg] at h
    exact h.trans (cycle_opposite_iff u (-w)).symm
  cases b <;> simp [orientRay,aux]

end KChord
end Db666.D2Geometry
