import D2CyclicPorts

/-!
# One traversal for every extension of the primary assignment

The same seams work for all assignments preserving primary variables.
The parameter of a mark is a parameter of the actual boundary, and
evaluating the trace there returns the point on the original edge.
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

open Real BandPortAt

namespace BandChart

noncomputable def arc (A : BandChart D c r) (w : ℕ → ℝ) (j : Fin 8) : Set S.Point :=
  A.trace '' Icc (w j.val) (w (j.val + 1))

/-- The assertions are about the same pair of functions w and u. -/
structure Tour (A : BandChart D c r) (w : ℕ → ℝ) (u : BandPortAt D c r → ℝ)
    (fn : Assign) : Prop where
  seams : StrictMonoOn w (Iic 8)
  period : w 8 = w 0 + 2 * π
  eight : Eight {p | D.band c p ≤ r} {p | r ≤ D.band c p}
    (A.arc w) (fun i => A.trace (w i.val))
  mark : ∀ x, A.trace (u x) = P.edgePath x.f x.z
  inside : ∀ x, u x ∈ Ioo (w (x.key fn).slot.val) (w ((x.key fn).slot.val + 1))
  only : ∀ (x : BandPortAt D c r) j, P.edgePath x.f x.z ∈ A.arc w j ↔ j = (x.key fn).slot
  order : ∀ x y, u x < u y ↔ (x.key fn).lt (y.key fn)
  covered : ∀ p ∈ frontier {p | r ≤ D.band c p}, (∃ f, OnEdge T f p) ↔
    ∃! x, A.trace (u x) = p

variable {A : BandChart D c r} {w : ℕ → ℝ} {u : BandPortAt D c r → ℝ}

theorem Tour.banks (tour : A.Tour w u fn) (exactArcs : ExactArcs T)
    {e : Edge} {b : Bool} (X : x.Cross e b) (j : Fin 8) :
    P.edgePath x.f x.z ∈ A.arc w j ↔ j = armBank c e (X.side fn) := by
  rw [tour.only, X.key_slot exactArcs]

theorem Tour.first (tour : A.Tour w u fn) (exactArcs : ExactArcs T)
    (X : x.Term c.v1) (j : Fin 8) :
    P.edgePath x.f x.z ∈ A.arc w j ↔ j = 7 := by
  rw [tour.only, (X.key_first exactArcs fn).2.2]

theorem Tour.last (tour : A.Tour w u fn) (exactArcs : ExactArcs T)
    (X : x.Term c.v2) (j : Fin 8) :
    P.edgePath x.f x.z ∈ A.arc w j ↔ j = 3 := by
  rw [tour.only, (X.key_last exactArcs fn).2.2]

theorem Tour.hub (tour : A.Tour w u fn) (exactArcs : ExactArcs T)
    (stars : D.BandStars c (thetaRotations T) r) (X : x.Term c.u) :
    (P.edgePath x.f x.z ∈ A.arc w 1 ↔ x.f ∈ (sectors T c).1) ∧
    (P.edgePath x.f x.z ∈ A.arc w 5 ↔ x.f ∈ (sectors T c).2) := by
  rw [tour.only, tour.only, (X.key_hub exactArcs fn).2]
  rcases X.hub_side stars with up|down
  · have top : x.f ∈ (sectors T c).1 := up
    have notBot : x.f ∉ (sectors T c).2 := fun h =>
      (stars.top_u.mem_iff.mp top).2.2.asymm (stars.bot_u.mem_iff.mp h).2.2.rotate.rotate
    simp [top,notBot]
  · have bot : x.f ∈ (sectors T c).2 := down
    have notTop : x.f ∉ (sectors T c).1 := fun h =>
      (stars.top_u.mem_iff.mp h).2.2.asymm (stars.bot_u.mem_iff.mp bot).2.2.rotate.rotate
    simp [bot,notTop]

theorem Tour.order_first (tour : A.Tour w u fn) (exactArcs : ExactArcs T)
    (X : x.Term c.v1) (Y : y.Term c.v1) :
    u x < u y ↔ (cap₁ T c).idxOf x.f < (cap₁ T c).idxOf y.f := by
  rw [tour.order,PortKey.lt_of_time_eq (show (x.key fn).time = (y.key fn).time from
    (X.first exactArcs).trans (Y.first exactArcs).symm)]
  obtain ⟨a,b,_⟩ := X.key_first exactArcs fn
  obtain ⟨d,e,_⟩ := Y.key_first exactArcs fn
  simp [a,b,d,e]

theorem Tour.order_last (tour : A.Tour w u fn) (exactArcs : ExactArcs T)
    (X : x.Term c.v2) (Y : y.Term c.v2) :
    u x < u y ↔ (cap₂ T c).idxOf x.f < (cap₂ T c).idxOf y.f := by
  rw [tour.order,PortKey.lt_of_time_eq (show (x.key fn).time = (y.key fn).time from
    (X.last exactArcs).trans (Y.last exactArcs).symm)]
  obtain ⟨a,b,_⟩ := X.key_last exactArcs fn
  obtain ⟨d,e,_⟩ := Y.key_last exactArcs fn
  simp [a,b,d,e]

theorem Tour.order_bank (tour : A.Tour w u fn) (exactArcs : ExactArcs T)
    (keep : Agrees 1939 C.bandPrimary fn) {e d : Edge} {b b' : Bool} (X : x.Cross e b)
    (Y : y.Cross d b') (same : (x.key fn).slot = (y.key fn).slot) (ne : x.point ≠ y.point) :
    (u x < u y ↔ if X.side fn then (ordAlong e (bandForward c e) x.f y.f).eval fn = true
      else (ordAlong e (bandForward c e) y.f x.f).eval fn = true) ∧
    (u x < u y ↔ X.event.position C fn b < Y.event.position C fn b') := by
  rw [tour.order]
  exact ⟨(X.same_bank Y exactArcs keep same ne).2.2.2, X.key_lt_iff_position Y exactArcs keep same ne⟩

theorem Tour.cyclic (tour : A.Tour w u fn) (x y z : BandPortAt D c r) :
    (x.key fn).cw (y.key fn) (z.key fn) ↔
    (u x < u y ∧ u y < u z) ∨ (u y < u z ∧ u z < u x) ∨ (u z < u x ∧ u x < u y) := by
  simp only [tour.order,PortKey.cw]

theorem shared_tour (A : BandChart D c r) (B : D.DirectBand c r) (exactArcs : ExactArcs T)
    (stars : D.BandStars c (thetaRotations T) r) (C : CrossBlocks D) :
    ∃ w u, ∀ fn, Agrees 1939 C.bandPrimary fn → A.Tour w u fn := by
  have keep : Agrees 1939 C.bandPrimary C.bandPrimary := fun _ _ => rfl
  obtain ⟨w,u,steps,period,eight,pos,order⟩ := A.encoder_marked B exactArcs stars keep
  have atPoint (x : BandPortAt D c r) : P.edgePath x.f x.z = D.ψ.symm (x.point : Sphere) :=
    D.ψ.eq_symm_apply.mpr (D.realize x.f x.z)
  refine ⟨w,u,fun f agree => ⟨steps,period,eight,fun x => (pos x).1.trans (atPoint x).symm,
    ?_,?_,?_,?_⟩⟩
  · intro x
    rw [x.key_eq_primary exactArcs agree]
    exact (pos x).2.1
  · intro x j
    rw [x.key_eq_primary exactArcs agree,atPoint x]
    exact (pos x).2.2 j
  · intro x y
    rw [x.key_eq_primary exactArcs agree,y.key_eq_primary exactArcs agree]
    exact (order x y).symm
  · intro p hp
    rw [B.adapted.disks.frontier_out] at hp
    have eq (x : BandPortAt D c r) : A.trace (u x) = p ↔ D.ψ p = (x.point : Sphere) := by
      rw [(pos x).1, eq_comm, D.ψ.eq_symm_apply]
    constructor
    · intro on
      obtain ⟨x,hx,unique⟩ := B.port_at exactArcs hp on
      exact ⟨x,(eq x).mpr hx,fun y hy => unique y ((eq y).mp hy)⟩
    · rintro ⟨x,hx,_⟩
      exact ((B.port_iff exactArcs p).mpr ⟨x,(eq x).mp hx⟩).2

end BandChart
end Db666.D2Geometry
