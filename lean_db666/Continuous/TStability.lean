import TColors

/-!
# The same model works for every certified T cut

A change of the auxiliary variables does not affect any triangle
equation. We transfer the colors before invoking the cut checker, so
there is no variable-range assumption on the clauses of a certificate.
-/

namespace Db666.ThetaT

open D2Geometry SphereReduction Theta2610Encoder R3 KSignedSum

variable {a g : Assign} {e f i j : Edge} {stop : Option Edge} {s : Side}

private theorem stable_order (keep : Agrees 1939 a g)
    (hi : Cross e i) (hj : Cross e j) (ne : i ≠ j) :
    (orderLiteral e i j).eval g = (orderLiteral e i j).eval a := by
  rw [Lit.eval,Lit.eval,keep _ (D2Orientation.order_bound hi hj ne)]

theorem stable_term (keep : Agrees 1939 a g) (h : Valid e stop s) :
    evalTermTotal g (term e stop s) = evalTermTotal a (term e stop s) := by
  obtain ⟨corners,gate⟩ := h
  cases s with
  | spoke j r tail =>
    obtain ⟨he,hr,ne⟩ := corners
    have same :
        (if tail then orderLiteral j e r else orderLiteral j r e).eval g =
        (if tail then orderLiteral j e r else orderLiteral j r e).eval a := by
      split
      · exact stable_order keep he hr ne
      · exact stable_order keep hr he ne.symm
    cases stop with
    | none => exact same
    | some f =>
      obtain ⟨hj,hf,n⟩ := gate f rfl
      rw [term,evalTermTotal,evalTermTotal,same,stable_order keep (i := j) hj hf n]
  | base r x y =>
    obtain ⟨he,hx,hy,nx,ny⟩ := corners
    cases stop with
    | none =>
      rw [term,evalTermTotal,evalTermTotal,stable_order keep hx he nx,stable_order keep hy he ny]
    | some f =>
      obtain ⟨hr,hf,n⟩ := gate f rfl
      rw [term,evalTermTotal,evalTermTotal,stable_order keep hx he nx,
        stable_order keep hy he ny,stable_order keep (i := r) hr hf n]

theorem stable_equation (keep : Agrees 1939 a g) {t : Shape} (ht : t.Good)
    {v : TriEdge} (hv : v ∈ t.graph) :
    evalEdgeTotal g v.terms = evalEdgeTotal a v.terms := by
  obtain ⟨e,stop,he,target,rfl⟩ := mem_graph hv
  let ss := t.used e
  have ok : ∀ s ∈ ss, Valid e stop s := fun _ => used_valid ht he target
  suffices aux : ∀ b : Bool,
      (ss.map (term e stop)).foldl (fun x y => x ^^ evalTermTotal g y) b =
      (ss.map (term e stop)).foldl (fun x y => x ^^ evalTermTotal a y) b from aux false
  clear_value ss
  induction ss with
  | nil => exact fun _ => rfl
  | cons s ss ih =>
    intro b
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,stable_term keep (ok s List.mem_cons_self)]
    exact ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) _

theorem stable_triangles (keep : Agrees 1939 a g) (h : SatisfiesAllTris a graphs) :
    SatisfiesAllTris g graphs := by
  intro tri mem
  obtain ⟨color,eq⟩ := h tri mem
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
  exact ⟨color,fun v hv => (eq v hv).trans (stable_equation keep (shapes_good ht) hv).symm⟩

theorem certified_extension (sf : RelativeSchoenflies) {U : Drawing} (A : Chart U)
    (keep : Agrees 1939 (primaryAssign (read A)) g)
    {ws : List TCutWitness} (verified : verifyAllTCuts graphs ws = true) :
    CNF.eval g (ws.map TCutWitness.clause) = true :=
  verifyAllTCuts_cnf_sound verified g (stable_triangles keep (all_of_schoenflies A sf))

end Db666.ThetaT
