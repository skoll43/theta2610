import D2FirstPort
import D2ChordEncoding
import D2FirstLeg

/-!
# D2-04. The queried port of a leg on the first arm

There is a port on each side of the contact in the stored edge parameter.
The head queries the later port and the tail queries the earlier one.
For an active leg this is the first point of the closed band reached
from its exterior vertex, opposite the endpoint of its own middle chord.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {C : CrossBlocks D} {fn : Assign}

theorem FirstLeg.base_position (p : FirstLeg) (P : ParameterizedEdges T) :
    P.edgePath p.q.f (if p.head then 1 else 0) = T.vertexPos p.z := by
  unfold FirstLeg.head
  split
  · rename_i h
    rw [Path.target, eq_of_beq h]
  · rename_i h
    rw [Path.source, p.inc.resolve_right (fun eq => h (beq_iff_eq.mpr eq))]

namespace ChordTable

variable (L : ChordTable C r)

theorem first_bank_of_cross (cover : PortCoverage D c r) {g : Edge} (res : c.Residual g)
    (cross : theta2610SimpleGraph.mustCross g c.e1 = true) (head : Bool)
    (keep : Agrees 1939 C.bandPrimary fn) :
    ∃! Q : BandPortAt D c r, FirstPort (L.boundary c) g
      (some (D2Intervals.queryBank head ((sgnAlong g c.e1 (bandForward c c.e1)).eval fn))) Q ∧
        Q.Cross c.e1 head := by
  let event : BandCrossing c c.e1 := ⟨g, res, .inl rfl, cross⟩
  obtain ⟨Q, ⟨edge, X⟩, uniq⟩ := cover.crossing c.e1 event head
  change Q.f = g at edge
  refine ⟨Q, ⟨⟨edge, ?_⟩, X⟩, fun Y h => uniq Y ⟨h.1.edge, h.2⟩⟩
  intro j
  rw [((L.boundary c).read fn keep).1.banks L.exactArcs X, armBank, ite_eq_left rfl, ← edge]
  rfl

theorem first_bank (q : ChordInput) (cover : PortCoverage D q.c r)
    (cross : theta2610SimpleGraph.mustCross q.f q.c.e1 = true) (head : Bool)
    (keep : Agrees 1939 C.bandPrimary fn) :
    ∃! Q : BandPortAt D q.c r, FirstPort (L.boundary q.c) q.f
      (some (D2Intervals.queryBank head (q.s₁.eval fn))) Q ∧ Q.Cross q.c.e1 head :=
  L.first_bank_of_cross cover q.residual cross head keep

theorem first_leg_port (p : FirstLeg) (cover : PortCoverage D p.q.c r)
    (keep : Agrees 1939 C.bandPrimary fn) :
    ∃! Q : BandPortAt D p.q.c r, FirstPort (L.boundary p.q.c) p.q.f
      (some (p.bank.eval fn)) Q ∧ Q.Cross p.q.c.e1 p.head := by
  rw [p.bank_eval]
  exact L.first_bank p.q cover p.cross p.head keep

end ChordTable

namespace MiddleChord

variable {q : ChordInput} (M : MiddleChord D r q) {Q : BandPortAt D q.c r} {head : Bool}

theorem first_bank_time (edge : Q.f = q.f) (X : Q.Cross q.c.e1 head) :
    Q.t = M.left.t := by
  have hh := S.transverse_in_interior _ _ _ (P.crossingParameter_spec _ _ X.hc)
  rw [← X.time, edge] at hh
  exact P.injective q.f ((M.faces.contact₁.unique _).mp
    ⟨.inr (.inr hh.1), .inr (.inr hh.2)⟩)

theorem first_bank_side (edge : Q.f = q.f) (X : Q.Cross q.c.e1 head) :
    if head then M.left.t < Q.z else Q.z < M.left.t := by
  rw [← M.first_bank_time edge X]
  exact X.port

theorem first_bank_position (edge : Q.f = q.f) (X : Q.Cross q.c.e1 head) {a b : I}
    (piece : Piece (D.band q.c ∘ P.edgePath q.f) r M.left.t a b) :
    Q.z = if head then b else a := by
  obtain ⟨l, d, part, eq⟩ := X.endpoint
  have time : X.event.time P = M.left.t := X.time.symm.trans (M.first_bank_time edge X)
  have e : X.event.f = q.f := edge
  rw [time, e] at part
  obtain ⟨rfl, rfl⟩ := part.unique piece
  exact eq

/-- In stored order the queried port is the outer endpoint of the first
encounter. From the chosen end of the edge, it is the first band point. -/
structure FirstEntry (M : MiddleChord D r q) (head : Bool) (Q : BandPortAt D q.c r) : Prop where
  edge : Q.f = q.f
  contact : Q.t = M.left.t
  distinct : Q ≠ M.left
  points : Q.point ≠ M.left.point
  order : if head then M.right.t < M.left.z ∧ M.left.z < Q.t ∧ Q.t < Q.z ∧ Q.z < 1
    else 0 < Q.z ∧ Q.z < Q.t ∧ Q.t < M.left.z ∧ M.left.z < M.right.t
  level : D.band q.c (P.edgePath q.f Q.z) = r
  outside : ∀ t : I, (if head then Q.z < t else t < Q.z) →
    r < D.band q.c (P.edgePath q.f t)

/-- Intersecting the entire leg with the closed band leaves just its final point. -/
theorem FirstEntry.from_base {M : MiddleChord D r q} (entry : M.FirstEntry head Q)
    {t : I} (ht : t ∈ uIcc (if head then 1 else 0) Q.z) :
    D.band q.c (P.edgePath q.f t) ≤ r ↔ t = Q.z := by
  refine ⟨fun h => ?_, fun eq => eq.symm ▸ entry.level.le⟩
  by_contra ne
  apply h.not_gt
  apply entry.outside
  cases head
  · rw [ite_eq_right Bool.false_ne_true, uIcc_of_le unitInterval.nonneg'] at ht
    exact ht.2.lt_of_ne ne
  · rw [ite_eq_left rfl, uIcc_of_ge unitInterval.le_one'] at ht
    exact ht.1.lt_of_ne (Ne.symm ne)

theorem first_entry (B : D.DirectBand q.c r) (ex : ExactArcs T) (edge : Q.f = q.f)
    (X : Q.Cross q.c.e1 head) (ne : Q ≠ M.left) : M.FirstEntry head Q := by
  have time := M.first_bank_time edge X
  have points := (BandPortAt.point_injective B ex).ne ne
  have diff : Q.z ≠ M.left.z := by
    intro equal
    apply points
    rw [BandPortAt.point, BandPortAt.point, edge, M.faces.edge₁, equal]
  obtain ⟨a, b, l, d, two, _, facingL, _, _⟩ := M.faces.intervals B q.off
  have z := M.first_bank_position edge X two.first
  have side := M.first_bank_side edge X
  have level := Q.fiber.level
  rw [edge] at level
  rw [facingL, facing] at diff
  have earlier (t : I) (ha : t < a) (hl : t < l) :
      r < D.band q.c (P.edgePath q.f t) :=
    lt_of_not_ge fun h => ((two.sublevel t).mp h).elim
      (fun k => ha.not_ge k.1) (fun k => hl.not_ge k.1)
  have later (t : I) (hb : b < t) (hd : d < t) :
      r < D.band q.c (P.edgePath q.f t) :=
    lt_of_not_ge fun h => ((two.sublevel t).mp h).elim
      (fun k => hb.not_ge k.2) (fun k => hd.not_ge k.2)
  rcases two.gap with gap | gap
  · have xy := two.first.after.trans_lt (gap.lt.trans_le two.second.before)
    rw [ite_eq_left xy] at diff
    cases head
    · change Q.z = a at z
      change Q.z < M.left.t at side
      have pos := (two.first.incoming (unitInterval.nonneg'.trans_lt side)).1
      have mid := M.faces.toward₁.resolve_right (fun h => xy.not_gt (h.1.trans h.2))
      refine ⟨edge, time, ne, points, ?_, level, ?_⟩
      · rw [time]
        exact ⟨pos.trans_eq z.symm, side, mid⟩
      · intro t ht
        have ta := lt_of_lt_of_eq (show t < Q.z from ht) z
        exact earlier t ta ((ta.trans_le two.first.before).trans (two.first.after.trans_lt gap.lt))
    · exact (diff z).elim
  · have yx := two.second.after.trans_lt (gap.lt.trans_le two.first.before)
    rw [ite_eq_right yx.not_gt] at diff
    cases head
    · exact (diff z).elim
    · change Q.z = b at z
      change M.left.t < Q.z at side
      have hi := (two.first.outgoing (side.trans_le unitInterval.le_one')).2.1
      have mid := M.faces.toward₁.resolve_left (fun h => yx.not_gt (h.1.trans h.2))
      refine ⟨edge, time, ne, points, ?_, level, ?_⟩
      · rw [time]
        exact ⟨mid.1, mid.2, side, z.trans_lt hi⟩
      · intro t ht
        have bt := z.symm.trans_lt (show Q.z < t from ht)
        exact later t bt ((gap.lt.trans_le two.first.before).trans (two.first.after.trans_lt bt))

end MiddleChord

namespace ChordTable

variable (L : ChordTable C r) (p : FirstLeg) {Q : BandPortAt D p.q.c r}

theorem first_leg_active_iff (keep : Agrees 1939 C.bandPrimary fn)
    (port : FirstPort (L.boundary p.q.c) p.q.f (some (p.bank.eval fn)) Q) :
    p.guard.eval fn = false ↔ Q ≠ (L.entry p.q).left := by
  have left := (L.entry p.q).first_port (L.boundary p.q.c)
    ((L.entry p.q).values _ (L.band p.q.c) L.exactArcs keep).1
  rw [p.active_iff]
  constructor
  · intro opp same
    subst Q
    have bad := left.kind_unique port
    rw [opp] at bad
    simp at bad
  · intro ne
    have neq : (p.q.values fn).t1 ≠ some (p.bank.eval fn) := by
      intro eq
      rw [eq] at left
      exact ne (port.unique left L.exactArcs)
    cases eq : (p.q.values fn).t1 with
    | none => exact (p.free (left.corner L.exactArcs eq)).elim
    | some b =>
      rw [eq] at neq
      exact congrArg some (Bool.eq_not_of_ne (fun same => neq (congrArg some same)))

theorem first_leg_entry (keep : Agrees 1939 C.bandPrimary fn) (active : p.guard.eval fn = false)
    (port : FirstPort (L.boundary p.q.c) p.q.f (some (p.bank.eval fn)) Q)
    (X : Q.Cross p.q.c.e1 p.head) : (L.entry p.q).FirstEntry p.head Q :=
  (L.entry p.q).first_entry (L.band p.q.c) L.exactArcs port.edge X
    ((L.first_leg_active_iff p keep port).mp active)

end ChordTable

end Db666.D2Geometry
