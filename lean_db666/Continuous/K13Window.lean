import K13Times
import K13Trim

/-!
# Trimming a claw interval against a two-arm band

On a residual edge the two pieces are centred at the two selected hit
times. The remaining arm meets the edge outside the band, either at its
tip or at a crossing between residual edges. This also leaves every
vertex away from the claw fixed when trimming a terminal leg.
-/

open scoped unitInterval

namespace Db666.K13

open Theta2610Encoder D2Incidence D2Geometry ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {p : Bool} {i j k : Arm} {lt : i < j} {g : Edge}
variable {r : ℝ} (B : D.DirectBand (twoCut p i j lt) r)
variable {u v : I}
include B

theorem two_hits (hg : isSpoke p g = false) :
    ∃ a b l d, Two (D.band (twoCut p i j lt) ∘ P.edgePath g) r
      (hitTime P p g i) (hitTime P p g j) a b l d := by
  let q := clawInput p i j lt g hg
  obtain ⟨x,y,a,b,l,d,two,code,_⟩ := B.adapted.chords g q.residual q.off
  have hx := (contact_iff_hitTime P hg i x).mp code.first
  have hy := (contact_iff_hitTime P hg j y).mp code.second
  exact ⟨a,b,l,d,hx ▸ hy ▸ two⟩

theorem other_outside (hg : isSpoke p g = false) (ki : k ≠ i) (kj : k ≠ j) :
    r < D.band (twoCut p i j lt) (P.edgePath g (hitTime P p g k)) := by
  apply B.adapted.outside
  have ct := hitTime_contact P hg k
  by_cases atTip : Incident theta2610SimpleGraph g (tip p k)
  · have distinct : ∀ (p : Bool) (k i : Arm), k ≠ i → tip p k ≠ tip p i := by decide
    exact .inl ⟨tip p k, fun eq => (isSpoke_false_iff p g).mp hg ((show tip p k = hub p from eq) ▸ atTip),
      distinct p k i ki, distinct p k j kj, ct.corner.mpr atTip⟩
  exact .inr ⟨g, spoke p k, (clawInput p i j lt g hg).residual,
    ⟨spoke_ne_of_ne p ki, spoke_ne_of_ne p kj⟩,
    ct.crossing.mpr ⟨(isSpoke_false_iff p g).mp hg,atTip⟩⟩

theorem interior_outside {z : Vertex} {x : S.Point} (hz : interior p z = true)
    (eq : x = T.vertexPos z) : r < D.band (twoCut p i j lt) x := by
  have off : z ≠ hub p := bne_iff_ne.mp (Bool.and_eq_true_iff.mp hz).1
  have avoid (k : Arm) : z ≠ tip p k := by
    have h := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hz).2
    intro e
    have clash := h.symm.trans ((tipOf_iff p z k).mpr e)
    cases clash
  exact B.adapted.outside _ (.inl ⟨z,off,avoid i,avoid j,eq⟩)

theorem trim_window (hg : isSpoke p g = false) (ne : u ≠ v)
    (gap : ∀ k, ¬ BetweenContacts u (hitTime P p g k) v)
    (hu : ∃ k, u = hitTime P p g k)
    (hv : (∃ k, v = hitTime P p g k) ∨
      ∃ z, interior p z = true ∧ P.edgePath g v = T.vertexPos z) :
    ∃ t w, Trimmed (D.band (twoCut p i j lt) ∘ P.edgePath g) r u v t w := by
  obtain ⟨a,b,l,d,two⟩ := two_hits B hg
  have classify {x : I} (hx : ∃ k, x = hitTime P p g k) :
      x = hitTime P p g i ∨ x = hitTime P p g j ∨
        r < D.band (twoCut p i j lt) (P.edgePath g x) := by
    obtain ⟨k,rfl⟩ := hx
    by_cases ki : k = i
    · exact .inl (by rw [ki])
    by_cases kj : k = j
    · exact .inr (.inl (by rw [kj]))
    exact .inr (.inr (other_outside B hg ki kj))
  refine two.trim ne (classify hu) ?_ (gap i) (gap j)
  rcases hv with hit | ⟨z,hz,eq⟩
  · exact classify hit
  · exact .inr (.inr (interior_outside B hz eq))

end Db666.K13
