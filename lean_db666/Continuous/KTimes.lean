import KZero

/-!
# K2. Times of the geometric events

Both parameters are read from the same point on two simple chords.
Slots that do not meet are ignored when testing a gap in the traversal.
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

def At (s : Bool × Bool) (p : I × I) : Prop :=
  L.path p.1 = M.path p.2 ∧ L.path p.1 ∈ L.contact M s

open scoped Classical in
noncomputable def times (s : Bool × Bool) : I × I :=
  if h : ∃ p, L.At M s p then h.choose else (0,0)

noncomputable def firstTime (s : Bool × Bool) := (L.times M s).1
noncomputable def time (s : Bool × Bool) := (L.times M s).2

variable (ex : ExactArcs T) (v : L.first.v ≠ M.first.v)
    (B : D.KAdapted e r) (keep : Agrees 1939 C.bandPrimary fn)

include ex v B keep

theorem at_times {s : Bool × Bool} (h : L.active M fn s) :
    L.path (L.firstTime M s) = M.path (L.time M s) ∧
    L.path (L.firstTime M s) ∈ L.contact M s ∧ M.path (L.time M s) ∈ L.contact M s := by
  obtain ⟨p,hp⟩ := (L.active_iff M ex v B keep s).mp h
  obtain ⟨i,hi⟩ := L.pick_mem _ hp.1
  obtain ⟨j,hj⟩ := M.pick_mem _ hp.2
  have w : ∃ q, L.At M s q := ⟨(i,j),hi.trans hj.symm,hi.symm ▸ hp⟩
  have pos : L.At M s (L.times M s) := by rw [times,dite_eq_left w]; exact w.choose_spec
  exact ⟨pos.1,pos.2,pos.1 ▸ pos.2⟩

theorem time_ne {s u : Bool × Bool}
    (h : L.active M fn s) (k : L.active M fn u) (ne : s ≠ u) : L.time M s ≠ L.time M u := by
  have a := L.at_times M ex v B keep h
  have b := L.at_times M ex v B keep k
  intro eq
  apply ne
  apply (L.one_slot M ex v (p := M.path (L.time M s))
    ⟨⟨_,a.1⟩,mem_range_self _⟩).unique a.2.2
  rw [eq]
  exact b.2.2

theorem no_contact {u : I} (avoid : ∀ s, L.active M fn s → L.time M s ≠ u) :
    M.path u ∉ range L.path := by
  intro hit
  obtain ⟨s,hs,_⟩ := L.one_slot M ex v (p := M.path u) ⟨hit,mem_range_self _⟩
  have act := (L.active_iff M ex v B keep s).mpr ⟨_,hs⟩
  exact avoid s act (M.path_injective ex
    ((L.one_point M ex v B keep act).unique (L.at_times M ex v B keep act).2.2 hs))

theorem gap {a b : I} (avoid : ∀ s, L.active M fn s → L.time M s ∉ Ioo a b)
    {u : I} (hu : u ∈ Ioo a b) : M.path u ∉ range L.path :=
  L.no_contact M ex v B keep fun s h eq => avoid s h (eq.symm ▸ hu)

end KChord
end Db666.D2Geometry
