import D2Unique
import D2BankContact
import D2Alternates

/-!
For the chosen chart, read a sign from the incoming side of each
crossing. Positive vertical normalisation preserves every such reading.
Bind those readings to actual boundary points and to the encoder literals.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder D2Orientation

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
section General
variable {G : SimpleGraphFin} {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {A : Straight P c} {r : ℝ}
variable {sign : Fin G.numEdges → Fin G.numEdges → Bool}

def ReadsSigns (A : Straight P c) (sign : Fin G.numEdges → Fin G.numEdges → Bool) : Prop :=
  ∀ i : BankContact A, Switch (A.φ ∘ P.edgePath i.e) i.t
    (along i.forward (sign i.e i.arm))

theorem ReadsSigns.scale (h : ReadsSigns A sign) (M : ℝ) (hm : 0 < M) :
    ReadsSigns (A.scale M hm) sign := by
  intro j
  have eq : A.φ (P.edgePath j.e j.t) = ((j.x, 0) : Plane) := by
    apply (verticalScale M hm).injective
    rw [show verticalScale M hm (A.φ (P.edgePath j.e j.t)) = _ from j.pos,
      verticalScale_coe, mul_zero]
  exact (h ⟨j.e, j.t, j.x, j.residual, j.interior, eq⟩).scale M hm

/-- A mandatory crossing actually supplies both ports. -/
theorem BankContact.has_piece (i : BankContact A) (exactArcs : ExactArcs T)
    (disk : CutDisk P c A.φ r) :
    ∃ a b, Piece (height ∘ A.φ ∘ P.edgePath i.e) r i.t a b := by
  have on := (range_iff P exactArcs i.e _).mp ⟨i.t,rfl⟩
  have path := i.on_path exactArcs
  have hu : ¬ Incident G i.e c.u := by
    intro h
    have eq := (c.hub_only T i.residual h _).mp ⟨on,path⟩
    exact T.edge_no_extra_vertex _ _ (eq ▸ (S.transverse_in_interior _ _ _
      (i.transverse exactArcs)).1)
  obtain ⟨x,y,a,b,l,d,pair,code,_⟩ := disk.adapted.chords i.e i.residual hu
  rcases path with left | right
  · have eq := P.injective i.e ((code.first.unique _).mp ⟨on,left⟩)
    exact ⟨a,b,eq.symm ▸ pair.first⟩
  · have eq := P.injective i.e ((code.second.unique _).mp ⟨on,right⟩)
    exact ⟨l,d,eq.symm ▸ pair.second⟩

def BankReading (A : Straight P c) (r : ℝ) (sign : Fin G.numEdges → Fin G.numEdges → Bool) :
    Prop :=
  ∀ i : BankContact A, ∀ a b, Piece (height ∘ A.φ ∘ P.edgePath i.e) r i.t a b →
    ∀ k, (A.φ (P.edgePath i.e a) ∈ stretch r k ↔
            k = bankIndex i.x (along i.forward (sign i.e i.arm))) ∧
         (A.φ (P.edgePath i.e b) ∈ stretch r k ↔
            k = bankIndex i.x (!(along i.forward (sign i.e i.arm))))

private theorem only_index {p : Sphere} (unique : ∃! i, p ∈ stretch r i)
    {i : Fin 8} (hi : p ∈ stretch r i) (k : Fin 8) :
    p ∈ stretch r k ↔ k = i :=
  ⟨fun hk => unique.unique hk hi, fun e => e.symm ▸ hi⟩

theorem ReadsSigns.banks (h : ReadsSigns A sign) (exactArcs : ExactArcs T)
    (strict : A.Strict) : ∀ᶠ r in 𝓝[>] (0 : ℝ), BankReading A r sign := by
  let _ := A.finite_contacts exactArcs
  have all := eventually_all.mpr (fun i : BankContact A =>
    switch_ports (A.radial i.e i.residual i.t (i.on_path exactArcs)) i.pos i.interior
      (i.mid exactArcs) (h i))
  filter_upwards [A.unique_ports exactArcs strict, all] with r unique read i a b piece k
  obtain ⟨ha,hb⟩ := read i a b piece
  obtain ⟨lt,gt⟩ := i.mid exactArcs
  exact ⟨only_index (unique i.e i.residual a (piece.incoming lt).2.2).2 ha k,
    only_index (unique i.e i.residual b (piece.outgoing gt).2.2).2 hb k⟩

structure SignedCut (A : Straight P c) (r : ℝ)
    (sign : Fin G.numEdges → Fin G.numEdges → Bool) : Prop where
  regular : RegularCut A r
  banks : BankReading A r sign

theorem ReadsSigns.signed_cut (h : ReadsSigns A sign) (exactArcs : ExactArcs T) :
    ∃ (M : ℝ) (hm : 0 < M) (δ : ℝ), 0 < δ ∧
      ∀ r, 0 < r → r ≤ δ → SignedCut (A.scale M hm) r sign := by
  obtain ⟨M,hm,strict⟩ := A.normalize exactArcs
  have all := ((A.scale M hm).regular exactArcs strict).and
    ((h.scale M hm).banks exactArcs strict)
  obtain ⟨δ,hd,both⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp all
  refine ⟨M,hm,δ,hd,fun _ hr hr' => ?_⟩
  obtain ⟨regular,banks⟩ := both ⟨hr,hr'⟩
  exact ⟨regular,banks⟩

end General

open Theta2610Encoder KSignedSum

variable {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} {c : Cut theta2610SimpleGraph} {A : Straight P c}
variable {sign : Edge → Edge → Bool} {r : ℝ}
variable {anti : ∀ e f, theta2610SimpleGraph.mustCross e f = true → sign e f = !(sign f e)}
variable {fn : Assign}

/-- In any extension of the primary assignment, the encoder's literal
identifies the incoming stretch. Negating it selects the outgoing stretch. -/
theorem SignedCut.sgnAlong (d : SignedCut A r sign) (exactArcs : ExactArcs T)
    (keep : Agrees 1939 (primaryAssign (P.toCrossingPattern sign anti)) fn)
    (i : BankContact A) :
    ∃ a b, Piece (height ∘ A.φ ∘ P.edgePath i.e) r i.t a b ∧
      ∀ k, (A.φ (P.edgePath i.e a) ∈ stretch r k ↔
            k = bankIndex i.x ((D2Orientation.sgnAlong i.e i.arm i.forward).eval fn)) ∧
           (A.φ (P.edgePath i.e b) ∈ stretch r k ↔
            k = bankIndex i.x (!((D2Orientation.sgnAlong i.e i.arm i.forward).eval fn))) := by
  obtain ⟨a,b,piece⟩ := i.has_piece exactArcs d.regular.disk
  refine ⟨a,b,piece,?_⟩
  rw [sgnAlong_eval keep i.forward (i.mustCross exactArcs)]
  exact d.banks i a b piece

end Db666.D2Geometry
