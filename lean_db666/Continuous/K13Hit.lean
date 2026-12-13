import K13Segment
import K13Trim

/-!
# Intersection signs before trimming

The crossing of two independent residual edges lies strictly outside
the closed band. Membership of that point can therefore be tested
against the original contact parameters on both edges.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry.MiddleChord

open D2Plane D2Incidence ContinuousCrossingOrder Theta2610Encoder D2Pair

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {r : ℝ} {q : ChordInput}
variable (M : MiddleChord D r q) (B : D.DirectBand q.c r) (A : BandChart D q.c r)
variable {g : Edge} {u v t w : I}

theorem path_between {x : I} (hx : D.path q.f x ∈ range M.path) :
    BetweenContacts M.left.t x M.right.t := by
  obtain ⟨s, eq⟩ := hx
  have param : chordTime M.left.z M.right.z s = x := D.path_injective q.f eq
  have inside := mem_uIcc.mp (param ▸ chordTime_mem M.left.z M.right.z s :
    x ∈ uIcc M.left.z M.right.z)
  have left := M.faces.toward₁
  have right := M.faces.toward₂
  grind [BetweenContacts]

theorem trimmed_same
    (tr : Trimmed (D.band q.c ∘ P.edgePath q.f) r u v t w)
    (avoid : ∀ x ∈ uIcc u v, ¬ BetweenContacts M.left.t x M.right.t) :
    ((M.sideBit A (D.path q.f t)).toNat : ℤ) - (M.sideBit A (D.path q.f w)).toNat = 0 := by
  apply M.segment_disjoint A tr.outside
  rw [Set.disjoint_left]
  rintro _ h ⟨x, hx, rfl⟩
  exact avoid x (uIcc_subset_uIcc tr.left_mem tr.right_mem hx) (M.path_between h)

theorem path_independent (ex : ExactArcs T) (fg : q.f ≠ g)
    (hit : D.path g t ∈ range M.path) : theta2610SimpleGraph.mustCross q.f g = true := by
  obtain ⟨s, eq⟩ := hit
  have time := (D.kTime_iff ex fg (chordTime M.left.z M.right.z s)).mp ⟨t, eq.symm⟩
  exact (P.kTime_interior_iff fg).mp (time ▸ M.stored_interior s)

private theorem crossing_same (fg : q.f ≠ g) (ind : theta2610SimpleGraph.mustCross q.f g = true) :
    P.edgePath q.f (P.crossingParameter q.f g ind) =
      P.edgePath g (P.crossingParameter g q.f ((theta2610SimpleGraph.mustCross_symm g q.f).trans ind)) := by
  rw [← P.kTime_cross fg ind, ← P.kTime_cross fg.symm]
  exact P.kTime_symm fg

include B

theorem path_hit_iff (ex : ExactArcs T) (hg : q.c.Residual g) (fg : q.f ≠ g)
    (ind : theta2610SimpleGraph.mustCross q.f g = true) :
    D.path g t ∈ range M.path ↔
      BetweenContacts M.left.t (P.crossingParameter q.f g ind) M.right.t ∧
      t = P.crossingParameter g q.f ((theta2610SimpleGraph.mustCross_symm g q.f).trans ind) := by
  have high : r < D.band q.c (P.edgePath q.f (P.crossingParameter q.f g ind)) :=
    (MeetInput.mk q g hg ind).outside B
  rw [M.between_iff_range B high, crossing_same (P := P) fg ind]
  constructor
  · rintro ⟨s, eq⟩
    have rev := (theta2610SimpleGraph.mustCross_symm g q.f).trans ind
    have time := ((D.kTime_iff ex fg.symm t).mp ⟨_, eq⟩).trans (P.kTime_cross fg.symm rev)
    exact ⟨⟨s, (D.path_eq.mp eq).trans (congrArg (P.edgePath g) time)⟩, time⟩
  · rintro ⟨⟨s, eq⟩, rfl⟩
    exact ⟨s, D.path_eq.mpr eq⟩

theorem path_off (ex : ExactArcs T) (hg : q.c.Residual g) (fg : q.f ≠ g)
    (ht : t = 0 ∨ t = 1 ∨ D.band q.c (P.edgePath g t) ≤ r) :
    D.path g t ∉ range M.path := by
  intro hit
  have ind := M.path_independent ex fg hit
  have rev := (theta2610SimpleGraph.mustCross_symm g q.f).trans ind
  have eq := ((M.path_hit_iff B ex hg fg ind).mp hit).2
  rw [eq] at ht
  rcases ht with first | last | low
  · exact P.crossingParameter_ne_zero _ _ rev first
  · exact P.crossingParameter_ne_one _ _ rev last
  · rw [← crossing_same fg ind] at low
    exact ((MeetInput.mk q g hg ind).outside B).not_ge low

theorem trimmed_inter_iff (ex : ExactArcs T) (hg : q.c.Residual g)
    (tr : Trimmed (D.band q.c ∘ P.edgePath g) r u v t w)
    (offX : D.path g t ∉ range M.path) (offY : D.path g w ∉ range M.path)
    (fg : q.f ≠ g) (ind : theta2610SimpleGraph.mustCross q.f g = true) :
    (range M.path ∩ D.path g '' uIcc t w).Nonempty ↔
      BetweenContacts M.left.t (P.crossingParameter q.f g ind) M.right.t ∧
      BetweenContacts u
        (P.crossingParameter g q.f ((theta2610SimpleGraph.mustCross_symm g q.f).trans ind)) v := by
  let z := P.crossingParameter g q.f ((theta2610SimpleGraph.mustCross_symm g q.f).trans ind)
  have high : r < D.band q.c (P.edgePath g z) := by
    unfold z
    rw [← crossing_same fg ind]
    exact (MeetInput.mk q g hg ind).outside B
  rw [tr.between z high]
  constructor
  · rintro ⟨_, hit, ⟨x, mem, rfl⟩⟩
    obtain ⟨left, eq⟩ := (M.path_hit_iff B ex hg fg ind).mp hit
    refine ⟨left, ?_⟩
    change x = z at eq
    rw [← eq]
    have ne₁ : x ≠ t := fun h => offX (h ▸ hit)
    have ne₂ : x ≠ w := fun h => offY (h ▸ hit)
    rcases mem_uIcc.mp mem with a | a
    · exact .inl ⟨a.1.lt_of_ne ne₁.symm, a.2.lt_of_ne ne₂⟩
    · exact .inr ⟨a.1.lt_of_ne ne₂.symm, a.2.lt_of_ne ne₁⟩
  · rintro ⟨left, inside⟩
    refine ⟨D.path g z, (M.path_hit_iff B ex hg fg ind).mpr ⟨left, rfl⟩, z, ?_, rfl⟩
    exact mem_uIcc.mpr (inside.imp (fun h => ⟨h.1.le, h.2.le⟩) (fun h => ⟨h.1.le, h.2.le⟩))

open scoped Classical in
theorem trimmed_hit (C : CrossBlocks D) (ex : ExactArcs T) (hg : q.c.Residual g)
    (tr : Trimmed (D.band q.c ∘ P.edgePath g) r u v t w)
    (offX : D.path g t ∉ range M.path) (offY : D.path g w ∉ range M.path) (fg : q.f ≠ g) :
    ((M.sideBit A (D.path g t)).toNat : ℤ) - (M.sideBit A (D.path g w)).toNat =
      if ind : theta2610SimpleGraph.mustCross q.f g = true then
        if BetweenContacts M.left.t (P.crossingParameter q.f g ind) M.right.t ∧
          BetweenContacts u
            (P.crossingParameter g q.f ((theta2610SimpleGraph.mustCross_symm g q.f).trans ind)) v
        then sign (decide (M.left.t < M.right.t)) * sign (decide (u < v)) *
          sign (C.frames.sign q.f g)
        else 0
      else 0 := by
  split
  · rename_i ind
    have test := M.trimmed_inter_iff B ex hg tr offX offY fg ind
    split
    · rename_i matched
      rw [M.segment_crossing B A C ex tr.ne tr.outside offX offY fg (test.mpr matched),
        decide_eq_decide.mpr (M.faces.order B q.off).1, decide_eq_decide.mpr tr.order]
    · rename_i missing
      exact M.segment_disjoint A tr.outside
        (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp (mt test.mp missing)))
  · rename_i dep
    apply M.segment_disjoint A tr.outside
    rw [Set.disjoint_left]
    rintro _ h ⟨x, _, rfl⟩
    exact dep (M.path_independent ex fg h)

end Db666.D2Geometry.MiddleChord
