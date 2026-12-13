import D2PolygonCross
import D2PolygonStars
import D2Prefix

/-!
# Two pole checks for Θ(2,6,10)

At a vertex of degree two there is no comparison once the reference
ray has been removed. At a vertex of degree three one cyclic test handles
all three references. The bit specifying reflection is the one determined
by the original dart permutation.
-/

namespace Db666.D2Geometry

open D2Plane D2Corners D2ThetaRotation D2Incidence ContinuousCrossingOrder
open Theta2610Encoder KSignedSum KDTrace

private def Turns {α : Type} [DecidableEq α] (p : α → Plane) (l : List α) : Prop :=
  ∀ e ∈ l, (afterRefCCW l e).Pairwise (fun i j => CycleCW (p e) (p j) (p i))

private theorem turns_pair {α : Type} [DecidableEq α] (p : α → Plane) {l : List α}
    (h : l.length = 2) : Turns p l := by
  intro e he
  have len : (afterRefCCW l e).length = 1 := by
    rw [← List.length_reverse, afterRefCCW_reverse, corner_length he, h]
  obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp len
  rw [eq]
  exact List.pairwise_singleton ..

private theorem turns_three {α : Type} [DecidableEq α] {a b c : α}
    (p : α → Plane) (nd : [a,b,c].Nodup) : Turns p [a,b,c] ↔ CycleCW (p a) (p c) (p b) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  constructor
  · intro h
    simpa [afterRefCCW, List.idxOf_cons] using h a (by simp)
  · intro h e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simpa [afterRefCCW, List.idxOf_cons] using h
    · simpa [afterRefCCW, List.idxOf_cons, nd.1.1] using h.rotate.rotate
    · simpa [afterRefCCW, List.idxOf_cons, nd.1.2, nd.2.1] using h.rotate

def PoleOrder (mirror : Bool) (p q r : Plane) : Prop :=
  if mirror then CycleCW p q r else CycleCW p r q

private theorem turns_pole {α : Type} [DecidableEq α] (p : α → Plane) (mirror : Bool)
    {a b c : α} (nd : [a,b,c].Nodup) :
    Turns p (if mirror then [c,b,a] else [a,b,c]) ↔ PoleOrder mirror (p a) (p b) (p c) := by
  cases mirror
  · exact turns_three p nd
  · have rev : [c,b,a].Nodup := List.nodup_reverse.mpr nd
    rw [ite_eq_left rfl, turns_three p rev]
    exact ⟨fun h => h.rotate, fun h => CycleCW.rotate (CycleCW.rotate h)⟩

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P}

noncomputable abbrev PlanarDrawing.thetaChord (D : PlanarDrawing P) :
    Fin 17 → Fin 18 → Plane := D.chord

/-- The lists before global reflection are [0,2,8] at 0 and [1,17,7] at 1. -/
def PlanarDrawing.Poles (D : PlanarDrawing P) : Prop :=
  let m := (extractTheta2610PoleBits T).1
  PoleOrder m (D.thetaChord 0 0) (D.thetaChord 0 2) (D.thetaChord 0 8) ∧
  PoleOrder m (D.thetaChord 1 1) (D.thetaChord 1 17) (D.thetaChord 1 7)

theorem PlanarDrawing.poles_iff (D : PlanarDrawing P) :
    D.Poles ↔ D.Realizes (thetaRotations T) := by
  let m := (extractTheta2610PoleBits T).1
  have zero : rotation m 0 = if m then [8,2,0] else [0,2,8] := by
    generalize m = b
    cases b <;> decide
  have one : rotation m 1 = if m then [7,17,1] else [1,17,7] := by
    generalize m = b
    cases b <;> decide
  unfold Poles
  change (PoleOrder m _ _ _ ∧ PoleOrder m _ _ _) ↔ ∀ v, Turns (D.thetaChord v) (rotation m v)
  rw [← turns_pole (D.thetaChord 0) m (a:=0) (b:=2) (c:=8) (by decide),
    ← turns_pole (D.thetaChord 1) m (a:=1) (b:=17) (c:=7) (by decide), ← zero, ← one]
  refine ⟨fun h v => ?_, fun h => ⟨h 0, h 1⟩⟩
  by_cases hv : v = 0 ∨ v = 1
  · rcases hv with rfl | rfl
    · exact h.1
    · exact h.2
  exact turns_pair _ ((rotation_length _ _).trans (ite_eq_right hv))

/-- One polygonal drawing, one block at each crossing incidence, two local
rotation tests and a finite straightening certificate per cut suffice. -/
theorem theta_polygonal (hrot : theta2610RotOf T = .rot1) (exactArcs : ExactArcs T)
    (C : CrossBlocks D) (poles : D.Poles) (B : ∀ c, Straightening D c) :
    let F := C.frames
    let primary := primaryAssign (P.toCrossingPattern F.sign F.antisymm)
    (∀ d : Fin 36, T.origSigmaFin d = nextDart (extractTheta2610PoleBits T).1 d) ∧
    orderCNF.eval primary = true ∧
    ∃ (M : ℝ) (hm : 0 < M) (δ : ℝ), 0 < δ ∧
      ∀ r, 0 < r → r ≤ δ → ∀ c,
        OrientedCut (thetaRotations T) (((B c).chart exactArcs).scale M hm) r F.sign ∧
        ∀ fn, Agrees 1939 primary fn →
          LiteralReadings (((B c).chart exactArcs).scale M hm) r fn :=
  theta_oriented hrot exactArcs C.frames (fun c => (B c).chart exactArcs)
    (fun c => (B c).compatible C exactArcs)
    (fun c => (B c).stars exactArcs (D.poles_iff.mp poles))

/-- The auxiliary operations still require their own geometric readings. -/
theorem polygonal_prefix (hrot : theta2610RotOf T = .rot1) (exactArcs : ExactArcs T)
    (C : CrossBlocks D) (poles : D.Poles) (B : ∀ c, Straightening D c)
    (ss : List Step) (hv : valid 1939 ss = true)
    (hr : readings T (P.toCrossingPattern C.frames.sign C.frames.antisymm) 1939
      (primaryAssign (P.toCrossingPattern C.frames.sign C.frames.antisymm)) orderCNF ss) :
    let F := C.frames
    let primary := primaryAssign (P.toCrossingPattern F.sign F.antisymm)
    let full := run 1939 primary ss
    Agrees 1939 primary full ∧ (orderCNF ++ emitTrace 1939 ss).eval full = true ∧
    ∃ (M : ℝ) (hm : 0 < M) (δ : ℝ), 0 < δ ∧
      ∀ r, 0 < r → r ≤ δ → ∀ c,
        OrientedCut (thetaRotations T) (((B c).chart exactArcs).scale M hm) r F.sign ∧
        LiteralReadings (((B c).chart exactArcs).scale M hm) r full :=
  oriented_prefix hrot exactArcs C.frames (fun c => (B c).chart exactArcs)
    (fun c => (B c).compatible C exactArcs)
    (fun c => (B c).stars exactArcs (D.poles_iff.mp poles)) ss hv hr

end Db666.D2Geometry
