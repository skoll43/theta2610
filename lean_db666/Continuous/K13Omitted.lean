import K13Times
import K13Exterior

/-!
# K₁,₃. The spoke omitted from a two-arm cut

Both facing ports lie strictly between the two contact times on the
residual edge. Hence an active chord misses the entire third spoke,
including its two endpoints. Its exposed subarc is a single leg from the
hub port. Every point of that subarc reads the same side of the chord.
-/

open Set
open scoped unitInterval

namespace Db666.K13

open Theta2610Encoder D2Plane D2Geometry D2Incidence ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {r : ℝ} {f : Edge} {q : ChordInput}

private theorem between_ports (M : MiddleChord D r q) (s : I) :
    BetweenContacts M.left.t (chordTime M.left.z M.right.z s) M.right.t := by
  have h := M.faces.toward₁
  have k := M.faces.toward₂
  have mem := mem_uIcc.mp (chordTime_mem M.left.z M.right.z s)
  unfold BetweenContacts at *
  grind

private theorem exposed_interval {g : I → ℝ} {a b : I}
    (low : ∀ t, g t ≤ r ↔ t ∈ Icc a b)
    (endpt : (a = 0 ∧ 0 < b ∧ ∀ t, g t = r ↔ t = b) ∨
      (b = 1 ∧ a < 1 ∧ ∀ t, g t = r ↔ t = a)) :
    ∃ w ∈ Icc a b, g w = r ∧ ∀ t, r ≤ g t → ∀ u ∈ uIcc t w, r ≤ g u := by
  rcases endpt with ⟨rfl, pos, only⟩ | ⟨rfl, lt, only⟩
  · have outside (u : I) : r ≤ g u ↔ b ≤ u := by
      rw [le_iff_lt_or_eq, lt_iff_not_ge, eq_comm (a := r), only, low, mem_Icc,
        and_iff_right unitInterval.nonneg']
      grind
    refine ⟨b, right_mem_Icc.mpr pos.le, (only b).mpr rfl, fun t ht u hu => (outside u).mpr ?_⟩
    rw [uIcc_of_ge ((outside t).mp ht)] at hu
    exact hu.1
  · have outside (u : I) : r ≤ g u ↔ u ≤ a := by
      rw [le_iff_lt_or_eq, lt_iff_not_ge, eq_comm (a := r), only, low, mem_Icc,
        and_iff_left unitInterval.le_one']
      grind
    refine ⟨a, left_mem_Icc.mpr lt.le, (only a).mpr rfl, fun t ht u hu => (outside u).mpr ?_⟩
    rw [uIcc_of_le ((outside t).mp ht)] at hu
    exact hu.2

/-- A residual edge incident to the hub and disjoint from the chord
has a single terminal port accessible from its entire closed exterior. -/
theorem hub_leg_access (M : MiddleChord D r q) (B : D.DirectBand q.c r) (ex : ExactArcs T)
    (hf : q.c.Residual f) (inc : Incident theta2610SimpleGraph f q.c.u)
    (off : Disjoint (range M.path) (range (D.path f))) :
    ∃ X : BandPortAt D q.c r, X.f = f ∧ X.Term q.c.u ∧
      ∀ z ∈ range (D.path f), r ≤ tubeHeight (range (D.spine q.c)) z →
        JoinedIn M.free z X.point := by
  obtain ⟨t, a, b, hit, piece, low, ends⟩ := B.adapted.legs f hf inc
  obtain ⟨w, mem, level, high⟩ := exposed_interval
    (g := D.band q.c ∘ P.edgePath f) low
    (ends.imp (fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩) (fun h => ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩))
  have on : q.c.OnPath T (P.edgePath f t) := by
    rw [hit, q.c.vertex_on_path]
    exact .inl rfl
  obtain ⟨i, spine⟩ := (D.on_spine ex q.c f t).mpr on
  let X : BandPortAt D q.c r := ⟨f, t, w, i, ⟨hf, level, on, a, b, piece, mem⟩, spine⟩
  have tt := P.injective f (hit.trans (terminal_pos P inc).symm)
  refine ⟨X, rfl, ⟨inc, tt, a, b, tt ▸ piece, mem, level⟩, ?_⟩
  rintro z ⟨u, rfl⟩ hz
  have eq (v : I) :
      (D.band q.c ∘ P.edgePath f) v = tubeHeight (range (D.spine q.c)) (D.path f v) := by
    exact congrArg (tubeHeight (range (D.spine q.c))) (D.realize f v)
  change JoinedIn M.free (D.path f u) (D.path f w)
  refine ⟨⟨⟨D.path f ∘ chordTime u w,
    (D.path_continuous f).comp (chordTime_continuous ..)⟩, by simp, by simp⟩, ?_⟩
  intro v
  change D.path f (chordTime u w v) ∈ M.free
  exact ⟨(high u (by rwa [eq]) _ (chordTime_mem u w v)).trans_eq (eq _),
    fun h => disjoint_left.mp off h (mem_range_self _)⟩

variable {p : Bool} {c : Chord} (cm : c ∈ chords p)
variable (M : MiddleChord D r (clawInput p c.x.k c.y.k (chord_lt cm) c.f (chord_not_spoke cm)))
variable {sg : Edge → Edge → Bool}
    {anti : ∀ e x, theta2610SimpleGraph.mustCross e x = true → sg e x = !(sg x e)}

/-- A closed chord clipped to its facing ports misses all three spokes.
A point in common would have a time strictly between consecutive hits. -/
theorem chord_spoke_disjoint (ex : ExactArcs T)
    (active : c.Consecutive (P.toCrossingPattern sg anti) p) (k : Arm) :
    Disjoint (range M.path) (range (D.path (spoke p k))) := by
  apply disjoint_left.mpr
  rintro _ ⟨s, rfl⟩ hit
  have first : M.left.t = hitTime P p c.f c.x.k :=
    (contact_iff_hitTime P (chord_not_spoke cm) _ _).mp M.faces.contact₁
  have last : M.right.t = hitTime P p c.f c.y.k :=
    (contact_iff_hitTime P (chord_not_spoke cm) _ _).mp M.faces.contact₂
  have eq : chordTime M.left.z M.right.z s = hitTime P p c.f k :=
    (hitTime_mem_iff D ex (chord_not_spoke cm) k _).mp hit
  have gap := between_ports M s
  rw [first, last, eq] at gap
  apply active k
  simp only [StrictGap, hitRank_lt_iff P sg anti]
  exact gap

variable (B : D.DirectBand (twoCut p c.x.k c.y.k (chord_lt cm)) r)
include B

/-- From any point on the exposed part of the omitted spoke, follow the
spoke to its hub port without entering the open band or hitting the chord. -/
theorem omitted_joined (ex : ExactArcs T)
    (active : c.Consecutive (P.toCrossingPattern sg anti) p)
    {k : Arm} (ki : k ≠ c.x.k) (kj : k ≠ c.y.k)
    {z : Plane} (hz : z ∈ range (D.path (spoke p k)))
    (level : r ≤ tubeHeight (range (D.spine (twoCut p c.x.k c.y.k (chord_lt cm)))) z) :
    ∃ X : BandPortAt D (twoCut p c.x.k c.y.k (chord_lt cm)) r,
      X.f = spoke p k ∧ X.Term (hub p) ∧ JoinedIn M.free z X.point := by
  have inc := ((spoke_ends p k).incident _).mpr (.inl rfl)
  obtain ⟨X, edge, term, link⟩ := hub_leg_access (f := spoke p k) M B ex
    ⟨(spoke_inj p).ne ki, (spoke_inj p).ne kj⟩ inc
    (chord_spoke_disjoint cm M ex active k)
  exact ⟨X, edge, term, link z hz level⟩

/-- Side evaluation on the omitted spoke reduces to the single hub germ. -/
theorem omitted_side (ex : ExactArcs T)
    (active : c.Consecutive (P.toCrossingPattern sg anti) p)
    {k : Arm} (ki : k ≠ c.x.k) (kj : k ≠ c.y.k)
    {z : Plane} (hz : z ∈ range (D.path (spoke p k)))
    (level : r ≤ tubeHeight (range (D.spine (twoCut p c.x.k c.y.k (chord_lt cm)))) z)
    (A : BandChart D (twoCut p c.x.k c.y.k (chord_lt cm)) r) :
    ∃ X : BandPortAt D (twoCut p c.x.k c.y.k (chord_lt cm)) r,
      X.f = spoke p k ∧ X.Term (hub p) ∧ (M.side A z ↔ A.cw M.left.point X.point M.right.point) := by
  obtain ⟨X, edge, term, link⟩ := omitted_joined cm M B ex active ki kj hz level
  exact ⟨X, edge, term, M.side_at_access B A X.level link⟩

end Db666.K13
