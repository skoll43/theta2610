import D2ConcreteTheta
import Db666Verify.EdgeChainRealization

/-!
# Reversing every local rotation

The vertex cycles run backwards. On faces, exchanging the two ends of
each planarized edge conjugates the old face permutation to the inverse
of the new one. The geometric arcs, crossing points and endpoint darts
are retained throughout.
-/

namespace Db666.D2Geometry

private def inverseOrbits {n : ℕ} {f g : Fin n → Fin n}
    (D : OrbitDecomposition f) (left : Function.LeftInverse g f) :
    OrbitDecomposition g where
  orbits := D.orbits
  nonempty := D.nonempty
  closed := by
    intro c hc d hd
    let step : {a // a ∈ c} → {a // a ∈ c} :=
      fun a => ⟨f a.val, D.closed c hc a.val a.property⟩
    have inj : Function.Injective step :=
      fun _ _ eq => Subtype.ext (left.injective (congrArg Subtype.val eq))
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective inj ⟨d, hd⟩
    have eq : f x.val = d := congrArg Subtype.val hx
    rw [← eq, left x.val]
    exact x.property
  nodup_flatten := D.nodup_flatten
  complete := D.complete

private theorem iterFun_eq_iterate {α : Type} (f : α → α) (k : ℕ) (x : α) :
    iterFun f k x = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterFun, ih, Function.iterate_succ_apply']

private theorem reverse_period {α : Type} {f g : α → α}
    (l : Function.LeftInverse g f) (r : Function.LeftInverse f g) (k : ℕ) (d : α) :
    iterFun g k d = d ↔ iterFun f k d = d := by
  rw [iterFun_eq_iterate, iterFun_eq_iterate]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [h] using r.iterate k d
  · simpa only [h] using l.iterate k d

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable (T : TopologicalS2Thrackle S G)

private def reversedFaces : OrbitDecomposition (T.sigma ∘ @alphaFin T.numPlanarEdges) :=
  inverseOrbits
    (orbitDecompPullback T.faceDecomp alphaFin alphaFin alphaFin_involutive alphaFin_involutive)
    (fun d => by simp only [Function.comp_apply, alphaFin_involutive, T.sigma_right_inv])

private theorem reversedFaces_count : (reversedFaces T).count = T.faceDecomp.count :=
  orbitDecompPullback_count T.faceDecomp alphaFin alphaFin alphaFin_involutive alphaFin_involutive

/-- Sending k to -k fixes positions 0 and 2 while exchanging 1 and 3.
Only the second edge at a crossing changes its half-edge sign. -/
private def reversedDir (d : Fin (2 * T.numPlanarEdges)) : Bool :=
  match T.dartVert d with
  | .inl _ => T.dartDir d
  | .inr x =>
    if T.dartEdge d = (T.crossingPair x).1 then T.dartDir d else !T.dartDir d

private theorem reversedDir_crossing (x : Fin T.numCrossVerts) (k : Fin 4) :
    reversedDir T (T.crossDart x (-k)) = decide (k.val ≥ 2) := by
  have ne : (T.crossingPair x).2 ≠ (T.crossingPair x).1 :=
    fun eq => (T.crossingPair_geom x).1.ne' (congrArg Fin.val eq)
  rw [reversedDir, T.crossDart_vert, T.crossDart_edge, T.crossDart_dir]
  fin_cases k <;> simp [ne, show -(2 : Fin 4) = 2 by decide, show -(3 : Fin 4) = 1 by decide]

/-- Reverse cyclic incidence data while keeping the underlying drawing.
The final argument is the Euler test for the inverse permutation array. -/
def reverseRotation (chi : eulerChar (finToArr T.sigmaInv) = 2) :
    TopologicalS2Thrackle S G where
  vertexPos := T.vertexPos
  vertexPos_inj := T.vertexPos_inj
  edgeArc := T.edgeArc
  edge_endpoints := T.edge_endpoints
  edge_no_extra_vertex := T.edge_no_extra_vertex
  adj_no_interior_intersection := T.adj_no_interior_intersection
  disjoint_exists_transverse := T.disjoint_exists_transverse
  disjoint_unique_intersection := T.disjoint_unique_intersection
  no_triple_crossing := T.no_triple_crossing
  numCrossVerts := T.numCrossVerts
  crossPos := T.crossPos
  crossPos_inj := T.crossPos_inj
  crossPos_surj := T.crossPos_surj
  crossingOf := T.crossingOf
  crossingPair := T.crossingPair
  crossingOf_some_iff := T.crossingOf_some_iff
  crossingPair_geom := T.crossingPair_geom
  numPlanarEdges := T.numPlanarEdges
  sigma := T.sigmaInv
  sigmaInv := T.sigma
  sigma_left_inv := T.sigma_right_inv
  sigma_right_inv := T.sigma_left_inv
  dartVert := T.dartVert
  dartVert_sigma := by
    intro d
    exact (T.dartVert_sigma (T.sigmaInv d)).symm.trans (congrArg T.dartVert (T.sigma_right_inv d))
  dartEdge := T.dartEdge
  dartDir := reversedDir T
  dartEdge_twin := T.dartEdge_twin
  endpointDart := T.endpointDart
  endpointDartInv := T.endpointDartInv
  endpointDart_vert := T.endpointDart_vert
  endpointDart_edge := T.endpointDart_edge
  endpointDart_left_inv := T.endpointDart_left_inv
  endpointDart_right_inv := T.endpointDart_right_inv
  origVert_single_cycle := by
    intro v d hd hv
    obtain ⟨min, cycle⟩ := T.origVert_single_cycle v d hd hv
    have eq := reverse_period (f := T.sigma) (g := T.sigmaInv)
      T.sigma_left_inv T.sigma_right_inv
    exact ⟨fun j hj hk h => min j hj hk ((eq j d).mp h), (eq _ d).mpr cycle⟩
  subdivided_edge_twin_is_crossing := T.subdivided_edge_twin_is_crossing
  crossDart := fun x k => T.crossDart x (-k)
  crossDart_vert := fun x k => T.crossDart_vert x (-k)
  crossDart_inj := fun x i j eq => neg_injective (T.crossDart_inj x (-i) (-j) eq)
  crossDart_surj := by
    intro x d hd
    obtain ⟨k, hk⟩ := T.crossDart_surj x d hd
    exact ⟨-k, by rw [neg_neg, hk]⟩
  crossDart_sigma := by
    intro x k
    apply Function.LeftInverse.injective (f := T.sigma) (g := T.sigmaInv) T.sigma_left_inv
    rw [T.sigma_right_inv, T.crossDart_sigma]
    apply congrArg (T.crossDart x)
    revert k
    decide
  crossDart_edge := by
    intro x k
    have parity : ∀ i : Fin 4, (-i).val % 2 = i.val % 2 := by decide
    rw [T.crossDart_edge, parity]
  crossDart_dir := reversedDir_crossing T
  numFaces := T.numFaces
  vertexDecomp := inverseOrbits T.vertexDecomp T.sigma_left_inv
  vertexDecomp_count := T.vertexDecomp_count
  faceDecomp := reversedFaces T
  faceDecomp_count := (reversedFaces_count T).trans T.faceDecomp_count
  schoenflies_euler_chi := by
    rw [reversedFaces_count]
    exact T.schoenflies_euler_chi
  combMap_euler_chi := chi

theorem reverseRotation_origSigmaFin (chi : eulerChar (finToArr T.sigmaInv) = 2)
    (d : Fin (2 * G.numEdges)) :
    (reverseRotation T chi).origSigmaFin (T.origSigmaFin d) = d := by
  apply (reverseRotation T chi).endpointDart_pack_inj
  rw [(reverseRotation T chi).endpointDart_origSigmaFin]
  change T.sigmaInv (T.endpointDart (unpackOrigDart (T.origSigmaFin d)).1
    (unpackOrigDart (T.origSigmaFin d)).2) = _
  rw [T.endpointDart_origSigmaFin, T.sigma_left_inv]
  rfl

section Theta

open D2ThetaRotation

variable (U : TopologicalS2Thrackle S theta2610SimpleGraph)
    (chi : eulerChar (finToArr U.sigmaInv) = 2)

private theorem nextDart_opposite (m : Bool) (d : Fin 36) : nextDart m (nextDart (!m) d) = d := by
  revert m d
  decide

theorem reverseRotation_nextDart (rot : theta2610RotOf U = .rot1) (d : Fin 36) :
    (reverseRotation U chi).origSigmaFin d = nextDart (!(extractTheta2610PoleBits U).1) d := by
  have h := reverseRotation_origSigmaFin U chi (nextDart (!(extractTheta2610PoleBits U).1) d)
  rw [origSigmaFin_rotation U rot, nextDart_opposite] at h
  exact h

/-- At both trivalent poles, reversing the permutation interchanges the
two possible successors of the reference dart. -/
theorem reverseRotation_bits (rot : theta2610RotOf U = .rot1) :
    extractTheta2610PoleBits (reverseRotation U chi) =
      (!(extractTheta2610PoleBits U).1, !(extractTheta2610PoleBits U).2) := by
  have opp : (extractTheta2610PoleBits U).2 = !(extractTheta2610PoleBits U).1 := by
    unfold theta2610RotOf at rot
    cases h : extractTheta2610PoleBits U with
    | mk a b => cases a <;> cases b <;> simp [h] at rot ⊢
  rw [opp]
  let read : (Fin 36 → Fin 36) → Bool × Bool := fun f =>
    (decide (f 0 = 16), decide (f 3 = 35))
  refine (congrArg read (funext (reverseRotation_nextDart U chi rot))).trans ?_
  cases (extractTheta2610PoleBits U).1 <;> decide

theorem reverseRotation_rot1 (rot : theta2610RotOf U = .rot1) :
    theta2610RotOf (reverseRotation U chi) = .rot1 := by
  unfold theta2610RotOf
  rw [reverseRotation_bits U chi rot]
  unfold theta2610RotOf at rot
  cases h : extractTheta2610PoleBits U with
  | mk a b => cases a <;> cases b <;> simp [h] at rot ⊢

end Theta

end Db666.D2Geometry
