import D2Signed
import D2SignExtension
import D2Frames
import D2Shear

/-!
# A single sign convention for a family of cuts

Local alternation determines the crossing bit within a fixed straightening.
For several cuts, use one oriented frame at each crossing, represented by
the two outgoing rays in that frame. In a cut chart, compare the two rays
through a positive linear change of coordinates. No derivatives of paths
or charts are used. The condition only concerns the two ray directions.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {A : Straight P c}

/-- The input refers to local directions and both open half-planes.
Neither a Boolean sign nor a boundary reading occurs among the hypotheses. -/
structure Compatible (F : Frames G) (A : Straight P c) : Prop where
  alternates : ∀ i : BankContact A, Alternates (A.φ ∘ P.edgePath i.e) i.t
  frame : ∀ i : BankContact A, ∃ L : PositiveFrame,
    (L.map (F.ray i.arm i.e)).2 = 0 ∧
    (0 < (L.map (F.ray i.arm i.e)).1 ↔ i.forward = true) ∧
    ∀ᶠ z in 𝓝 i.t, i.t < z → ∃ a : ℝ, 0 < a ∧ A.φ (P.edgePath i.e z) =
      ((i.x + a * (L.map (F.ray i.e i.arm)).1, a * (L.map (F.ray i.e i.arm)).2) : Plane)

theorem Compatible.reads {F : Frames G} (h : Compatible F A) (exactArcs : ExactArcs T) :
    ReadsSigns A F.sign := by
  intro i
  have ht := i.mid exactArcs
  obtain ⟨s,sw,_⟩ := switch_of_alternates
    (A.radial i.e i.residual i.t (i.on_path exactArcs)) i.pos i.interior ht (h.alternates i)
  obtain ⟨L,horiz,dir,ray⟩ := h.frame i
  have eq := F.switch (i.mustCross exactArcs) (x := i.x) ht L horiz dir ray sw
  exact eq ▸ sw

/-- Local construction, leaving every pair of residual edges unchanged. -/
theorem Straight.local_signed_cut (A : Straight P c) (exactArcs : ExactArcs T)
    (alt : ∀ i : BankContact A, Alternates (A.φ ∘ P.edgePath i.e) i.t)
    (base : Fin G.numEdges → Fin G.numEdges → Bool)
    (hb : ∀ e f, G.mustCross e f = true → base e f = !(base f e)) :
    ∃ sign : Fin G.numEdges → Fin G.numEdges → Bool,
      (∀ e f, G.mustCross e f = true → sign e f = !(sign f e)) ∧
      (∀ e f, c.Residual e → c.Residual f → sign e f = base e f) ∧
      ∃ (M : ℝ) (hm : 0 < M) (δ : ℝ), 0 < δ ∧
        ∀ r, 0 < r → r ≤ δ → SignedCut (A.scale M hm) r sign := by
  obtain ⟨sign,anti,rest,read⟩ := A.local_signs exactArcs alt base hb
  exact ⟨sign,anti,rest,ReadsSigns.signed_cut read exactArcs⟩

/-- A two-edge cut is determined by five finite indices. -/
theorem finite_cuts (G : SimpleGraphFin) : Finite (Cut G) := by
  apply Finite.of_injective (fun c : Cut G => (c.e1,c.e2,c.v1,c.u,c.v2))
  rintro ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

/-- Common parameters for every ordered two-edge cut. The scale is
chosen first. The same sign matrix is used in every cut. -/
theorem simultaneous_signed (exactArcs : ExactArcs T)
    (F : Frames G) (charts : ∀ c : Cut G, Straight P c)
    (frames : ∀ c, Compatible F (charts c)) :
    ∃ (M : ℝ) (hm : 0 < M) (δ : ℝ), 0 < δ ∧
      ∀ r, 0 < r → r ≤ δ → ∀ c, SignedCut ((charts c).scale M hm) r F.sign := by
  let _ := finite_cuts G
  have large := eventually_all.mpr fun c => (charts c).strict_scale exactArcs
  obtain ⟨M,hm,all⟩ := ((eventually_gt_atTop (0 : ℝ)).and large).exists
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c, SignedCut ((charts c).scale M hm) r F.sign := by
    apply eventually_all.mpr
    intro c
    have strict := all c hm
    have read := ((frames c).reads exactArcs).scale M hm
    filter_upwards [((charts c).scale M hm).regular exactArcs strict, read.banks exactArcs strict]
      with r h b using ⟨h,b⟩
  obtain ⟨δ,hd,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp small
  exact ⟨M,hm,δ,hd,fun _ hr hr' => h ⟨hr,hr'⟩⟩

/-- A concrete sufficient input. Flatten each graph by a global shear,
then choose one positive dilation and one width interval for the family. -/
theorem graph_cuts (exactArcs : ExactArcs T)
    (F : Frames G) (graphs : ∀ c : Cut G, GraphPath P c)
    (frames : ∀ c, Compatible F ((graphs c).straight exactArcs)) :
    ∃ (M : ℝ) (hm : 0 < M) (δ : ℝ), 0 < δ ∧
      ∀ r, 0 < r → r ≤ δ → ∀ c,
        SignedCut (((graphs c).straight exactArcs).scale M hm) r F.sign :=
  simultaneous_signed exactArcs F _ frames

end Db666.D2Geometry
