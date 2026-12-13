import D2RegularTheta
import D2TurnSignBridge
import D2CrossingArms

/-!
# All primary bits directly from the continuous drawing

At an independent pair the increasing arm of e, the increasing arm of d
and the decreasing arm of e form a tripod. Its clockwise turn represents
the negative determinant sign. No sign is read for an adjacent pair.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence ContinuousCrossingOrder Theta2610Encoder KSignedSum D2ThetaRotation

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]

namespace PlaneFamily

section General

variable {G : SimpleGraphFin} {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} (A : PlaneFamily P) (h : ExactArcs T)

noncomputable def turnSign (e d : Fin G.numEdges) : Bool :=
  if hc : G.mustCross e d = true then
    decide (¬ 0 < (A.crossing_tripod h e d hc false 0 1 2 (by decide) (by decide)).turn)
  else false

theorem turnSign_eq {ε : ℝ} {R : Redraw P} (rep : A.Represents h R ε)
    {D : PlanarDrawing R.edges} (paths : D.path = R.F) (C : CrossBlocks D)
    (e d : Fin G.numEdges) (hc : G.mustCross e d = true) :
    A.turnSign h e d = C.frames.sign e d := by
  apply Bool.eq_iff_iff.mpr
  rw [turnSign,dite_eq_left hc,decide_eq_true_iff,← A.sign_of_crossing h rep paths C e d hc]
  simp

theorem turnSign_antisymm (alt : A.Alternating h) (e d : Fin G.numEdges)
    (hc : G.mustCross e d = true) : A.turnSign h e d = !(A.turnSign h d e) := by
  obtain ⟨_,rep,_,paths,_,⟨C⟩⟩ := A.regularize h alt zero_lt_one
  rw [A.turnSign_eq h rep paths C e d hc,
    A.turnSign_eq h rep paths C d e ((G.mustCross_symm d e).trans hc)]
  exact C.frames.antisymm e d hc

end General

variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable (A : PlaneFamily P) (h : ExactArcs T)

noncomputable def continuousPrimary (alt : A.Alternating h) : Assign :=
  primaryAssign (P.toCrossingPattern (A.turnSign h) (A.turnSign_antisymm h alt))

private theorem sign_independent (e d : Edge) (mem : PrimaryKey.sign e d ∈ primaryKeys) :
    theta2610SimpleGraph.mustCross e d = true := by
  rcases List.mem_append.mp mem with key|key
  · obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp key
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hx
    obtain ⟨rfl,rfl⟩ := PrimaryKey.sign.inj eq
    exact (mem_independentEdges _ _).mp (List.mem_filter.mp hy).1
  · obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp key
    obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp hx
    obtain ⟨z,_,eq⟩ := List.mem_map.mp hy
    contradiction

theorem continuousPrimary_eq (alt : A.Alternating h) {ε : ℝ} {R : Redraw P}
    (rep : A.Represents h R ε) {D : PlanarDrawing R.edges} (paths : D.path = R.F)
    (C : CrossBlocks D) : A.continuousPrimary h alt = C.bandPrimary := by
  unfold continuousPrimary CrossBlocks.bandPrimary
  rw [R.toCrossingPattern]
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    rw [primaryAssign,primaryAssign]
    cases eq : primaryKeys[n]? with
    | none => rfl
    | some k =>
      have mem := List.mem_of_getElem? eq
      cases k with
      | order => rfl
      | sign e d => exact A.turnSign_eq h rep paths C e d (sign_independent e d mem)

end PlaneFamily

variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}

/-- The assignment uses only turns and crossing parameters of the continuous
input. Every positive tolerance admits one representative realizing those
bits for every sufficiently narrow band, simultaneously over all cuts. -/
theorem theta_from_turns (A : PlaneFamily P) (h : ExactArcs T)
    (rot : theta2610RotOf T = .rot1) (turns : A.CrossingTurns h)
    (poles : (A.system h).TurnPoles (extractTheta2610PoleBits T).1) :
    let primary := A.continuousPrimary h (A.alternating_of_turns h turns)
    (∀ d : Fin 36, T.origSigmaFin d = nextDart (extractTheta2610PoleBits T).1 d) ∧
    orderCNF.eval primary = true ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : Redraw P, A.Represents h R ε ∧
      ∃ D : PlanarDrawing R.edges, D.path = R.F ∧ D.ψ = Homeomorph.refl Sphere ∧
        D.Poles ∧ ∃ C : CrossBlocks D, C.bandPrimary = primary ∧
          ∃ ρ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ r, 0 < r → r ≤ δ → ∀ c, MarkedCut C c ρ r := by
  let alt := A.alternating_of_turns h turns
  obtain ⟨sig,_,rep,_,paths,_,_,C,eq,ok,_⟩ :=
    theta_continuous_bands A h rot alt poles zero_lt_one
  refine ⟨sig,?_,?_⟩
  · rw [A.continuousPrimary_eq h alt rep paths C,eq]
    exact ok
  · intro ε pos
    obtain ⟨_,R,w,D,coords,chart,pol,B,_,_,cuts⟩ := theta_continuous_bands A h rot alt poles pos
    exact ⟨R,w,D,coords,chart,pol,B,(A.continuousPrimary_eq h alt w coords B).symm,cuts⟩

end Db666.D2Geometry
