import D2PortAgreement
import D2PaddedPorts

/-!
# D2-01 for polygonal drawings of Θ(2,6,10)

A single radius bound is valid for all cuts. For a fixed cut and width
there is one traversal of the actual frontier, one set of eight seams,
and one injection of all its ports into the padded slots. These choices
work simultaneously for every assignment extending the primary literals.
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

open D2ThetaRotation

theorem BandPortAt.Position.extend {q : Fin 144} (h : BandPortAt.Position C C.bandPrimary x q)
    (exactArcs : ExactArcs T) (keep : Agrees 1939 C.bandPrimary fn) :
    BandPortAt.Position C fn x q := by
  refine ⟨h.first,h.last,h.hub,?_⟩
  intro e b X
  have side : X.side fn = X.side C.bandPrimary := by
    rw [← X.key_side exactArcs, ← X.key_side exactArcs, x.key_eq_primary exactArcs keep]
  change X.event.left fn b = X.event.left C.bandPrimary b at side
  rw [h.crossing X]
  unfold BandCrossing.position
  rw [side]

namespace BandChart

/-- Direct conversion to the original interval predicate whenever the three
marks are described by the two outer blocks of the finite boundary. -/
theorem SameOrder.inArc {A : BandChart D c r} {u : BandPortAt D c r → ℝ}
    {p : BandPortAt D c r → Fin 144} (order : A.SameOrder u p)
    {a b q : D2Intervals.Port 18} {s : D2Intervals.Side}
    (hx : p x = D2Intervals.position .e1 a)
    (hy : p y = D2Intervals.position s q)
    (hz : p z = D2Intervals.position .e2 b) :
    A.cw x.point y.point z.point ↔ D2Intervals.inArc a b s q = true := by
  rw [(order.2 x y z).1,hx,hy,hz]
  rfl

/-- Each point of an edge on the frontier is a unique mark. Both the
geometric coordinates and the arithmetic positions are shared. -/
def Encoded (A : BandChart D c r) (C : CrossBlocks D) : Prop :=
  ∃ (w : ℕ → ℝ) (u : BandPortAt D c r → ℝ) (p : BandPortAt D c r → Fin 144),
    A.SameOrder u p ∧
    (∀ i f, ¬OnEdge T f (A.trace (w (i : Fin 8).val))) ∧
    ∀ fn, Agrees 1939 C.bandPrimary fn →
      A.Tour w u fn ∧ ∀ x, BandPortAt.Position C fn x (p x)

theorem encoded (A : BandChart D c r) (B : D.DirectBand c r)
    (exactArcs : ExactArcs T) (stars : D.BandStars c (thetaRotations T) r)
    (C : CrossBlocks D) : A.Encoded C := by
  have keep : Agrees 1939 C.bandPrimary C.bandPrimary := fun _ _ => rfl
  obtain ⟨w,u,tour⟩ := A.shared_tour B exactArcs stars C
  obtain ⟨p,pos,pad,order⟩ := BandPortAt.positions B exactArcs stars keep
  have main := tour _ keep
  exact ⟨w,u,p,main.same_order B exactArcs stars keep pad order,
    main.no_seam,fun fn agree => ⟨tour fn agree,fun x => (pos x).extend exactArcs agree⟩⟩

end BandChart

structure MarkedCut (C : CrossBlocks D) (c : Cut theta2610SimpleGraph) (ρ r : ℝ) : Prop where
  localize : D.Localized c ρ r
  stars : D.BandStars c (thetaRotations T) r
  banks : C.BandBanks c r
  ports : PortCoverage D c r
  chart : ∃ A : BandChart D c r, A.Encoded C

/-- The simultaneous eight-stretch statement, with no straightening,
order of ports or boundary parametrization required as input. -/
theorem theta_marked_bands (hrot : theta2610RotOf T = .rot1)
    (exactArcs : ExactArcs T) (C : CrossBlocks D) (poles : D.Poles) :
    (∀ d : Fin 36, T.origSigmaFin d = nextDart (extractTheta2610PoleBits T).1 d) ∧
    orderCNF.eval C.bandPrimary = true ∧
    ∀ U : Cut theta2610SimpleGraph → Plane → Set Plane,
      (∀ c, ∀ p ∈ D.contacts c, U c p ∈ 𝓝 p) →
      ∃ ρ : ℝ, 0 < ρ ∧ (∀ c, D.Windows c (U c) ρ) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ r, 0 < r → r ≤ δ → ∀ c, MarkedCut C c ρ r := by
  let _ := finite_cuts theta2610SimpleGraph
  obtain ⟨rot,order,all⟩ := theta_adapted_bands hrot exactArcs C poles
  refine ⟨rot,order,fun U hu => ?_⟩
  obtain ⟨ρ,hρ,windows,δ,hd,lt,adapt⟩ := all U hu
  have more := eventually_all.mpr fun c =>
    (D.band_chart exactArcs c).and (C.band_banks exactArcs c)
  obtain ⟨ε,he,holds⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp more
  refine ⟨ρ,hρ,windows,min δ ε,lt_min hd he,(min_le_left _ _).trans_lt lt,?_⟩
  intro r hr h c
  obtain ⟨narrow,small⟩ := le_min_iff.mp h
  obtain ⟨loc,stars,_⟩ := adapt r hr narrow c
  obtain ⟨⟨A⟩,banks⟩ := holds ⟨hr,small⟩ c
  exact ⟨loc,stars,banks,banks.coverage exactArcs stars,A,A.encoded loc.direct exactArcs stars C⟩

/-- Convenience form when no particular contact windows have been fixed. -/
theorem theta_all_marked (hrot : theta2610RotOf T = .rot1)
    (exactArcs : ExactArcs T) (C : CrossBlocks D) (poles : D.Poles) :
    ∃ ρ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ r, 0 < r → r ≤ δ → ∀ c, MarkedCut C c ρ r := by
  obtain ⟨ρ,_,_,δ,hd,hlt,marks⟩ := (theta_marked_bands hrot exactArcs C poles).2.2
    (fun _ _ => univ) (fun _ _ _ => univ_mem)
  exact ⟨ρ,δ,hd,hlt,marks⟩

end Db666.D2Geometry
