import D2Stars
import D2Coherence

/-!
# Simultaneous compatibility of the vertex and crossing readings

The rotations are given in counterclockwise order at the vertex germs.
At a common width the actual exit points have the clockwise order used
by the encoder. Every terminal intersection used here is unique.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder D2Corners

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {A : Straight P c} {R : Rotations G}
variable {r : ℝ}

def ExitAt (A : Straight P c) (r : ℝ) (v : Fin G.numVerts)
    (e : Fin G.numEdges) (z : I) : Prop :=
  ∃ a b, Piece (height ∘ A.edge e) r (terminalTime G v e) a b ∧
    z ∈ Icc a b ∧ height (A.edge e z) = r

/-- Simultaneous selection, with no requirements on indices outside the star. -/
theorem CutDisk.select_exits (disk : CutDisk P c A.φ r) (exactArcs : ExactArcs T)
    {v : Fin G.numVerts} (path : c.OnPath T (T.vertexPos v))
    (eligible : Fin G.numEdges → Prop)
    (valid : ∀ e, eligible e → c.Residual e ∧ Incident G e v) :
    ∃ z : Fin G.numEdges → I, ∀ e, eligible e →
      ExitAt A r v e (z e) ∧ ∀ w, ExitAt A r v e w → w = z e := by
  classical
  have sel (e) : ∃ z, eligible e → ExitAt A r v e z ∧
      ∀ w, ExitAt A r v e w → w = z := by
    by_cases he : eligible e
    · obtain ⟨res, inc⟩ := valid e he
      obtain ⟨z,h,u⟩ := CutDisk.terminal_port_unique (A := A) disk exactArcs path res inc
      exact ⟨z,fun _ => ⟨h,u⟩⟩
    exact ⟨0,fun h => (he h).elim⟩
  exact ⟨fun e => (sel e).choose,fun e => (sel e).choose_spec⟩

def CapReading (R : Rotations G) (A : Straight P c) (v : Fin G.numVerts)
    (ref : Fin G.numEdges) (x r : ℝ) : Prop :=
  ∃ z q p, (∀ e ∈ cornerListCW (R.star v) ref,
    ExitAt A r v e (z e) ∧ ∀ w, ExitAt A r v e w → w = z e) ∧
    CapStar.Ports (R.star v) ref x A.edge p r z q

def HubReading (R : Rotations G) (A : Straight P c) (r : ℝ) : Prop :=
  ∃ (z : Fin G.numEdges → I) (q : Fin G.numEdges → Plane), HubRays (R.star c.u) c.e1 c.e2 q ∧
    ∀ i ∈ R.star c.u, c.Residual i →
      (ExitAt A r c.u i (z i) ∧ ∀ w, ExitAt A r c.u i w → w = z i) ∧
      A.edge i (z i) = ((r * (q i).1, r * (q i).2) : Plane) ∧
      (i ∈ (splitCornerU (R.star c.u) c.e1 c.e2).1 ↔ A.edge i (z i) ∈ stretch r 1) ∧
      (i ∈ (splitCornerU (R.star c.u) c.e1 c.e2).2 ↔ A.edge i (z i) ∈ stretch r 5)

theorem EndDirections.read {v ref x} (d : EndDirections R A v ref x)
    (exactArcs : ExactArcs T) (strict : A.Strict) (outer : CapAt R A v ref x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), CapReading R A v ref x r := by
  filter_upwards [(A.chart exactArcs).small_cuts exactArcs, (d.star strict outer).ports]
    with r disk ports
  obtain ⟨z, hz⟩ := CutDisk.select_exits (A := A) disk exactArcs outer.path
    (fun e => e ∈ cornerListCW (R.star v) ref)
    (fun e he => ⟨outer.residual e he, (R.incident _ _).mp
      ((mem_corner_iff (R.nodup _) outer.member).mp he).1⟩)
  obtain ⟨q,hq⟩ := ports z (fun i hi => (hz i hi).1)
  exact ⟨z,q,d.p,hz,hq⟩

theorem StarDirections.read_hub (d : StarDirections R A)
    (exactArcs : ExactArcs T) (strict : A.Strict) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), HubReading R A r := by
  have hub := d.hub strict
  filter_upwards [(A.chart exactArcs).small_cuts exactArcs, hub.ports, hub.split_ports]
    with r disk ports sides
  obtain ⟨z,hz⟩ := CutDisk.select_exits (A := A) disk exactArcs
    ((c.vertex_on_path T c.u).mpr (.inl rfl))
    (fun e => e ∈ R.star c.u ∧ c.Residual e)
    (fun e he => ⟨he.2,(R.incident _ _).mp he.1⟩)
  have selected : HubPorts (R.star c.u) c.e1 c.e2 A.edge (terminalTime G c.u) r z :=
    fun i hi h₁ h₂ => (hz i ⟨hi,h₁,h₂⟩).1
  obtain ⟨q,rays,coords⟩ := ports z selected
  exact ⟨z,q,rays,fun i hi h => ⟨hz i ⟨hi,h⟩, coords i hi h.1 h.2,
    sides z selected i hi h.1 h.2⟩⟩

structure OrientedCut (R : Rotations G) (A : Straight P c) (r : ℝ)
    (sign : Fin G.numEdges → Fin G.numEdges → Bool) : Prop where
  signed : SignedCut A r sign
  v1 : CapReading R A c.v1 c.e1 (-1) r
  v2 : CapReading R A c.v2 c.e2 1 r
  hub : HubReading R A r

theorem StarDirections.oriented (d : StarDirections R A) (exactArcs : ExactArcs T)
    (strict : A.Strict) {sign : Fin G.numEdges → Fin G.numEdges → Bool}
    (read : ReadsSigns A sign) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), OrientedCut R A r sign := by
  filter_upwards [A.regular exactArcs strict, read.banks exactArcs strict,
    d.first.read exactArcs strict (R.first A), d.second.read exactArcs strict (R.second A),
    d.read_hub exactArcs strict] with r reg banks v1 v2 hub using ⟨⟨reg,banks⟩,v1,v2,hub⟩

/-- All ordered adjacent pairs share one system of vertex rotations, one
antisymmetric sign table, one dilation factor and one bound on the width. -/
theorem simultaneous_oriented (exactArcs : ExactArcs T) (R : Rotations G)
    (F : Frames G) (charts : ∀ c : Cut G, Straight P c)
    (frames : ∀ c, Compatible F (charts c))
    (stars : ∀ c, StarDirections R (charts c)) :
    ∃ (M : ℝ) (hm : 0 < M) (δ : ℝ), 0 < δ ∧
      ∀ r, 0 < r → r ≤ δ → ∀ c, OrientedCut R ((charts c).scale M hm) r F.sign := by
  let _ := finite_cuts G
  have large := eventually_all.mpr fun c => (charts c).strict_scale exactArcs
  obtain ⟨M,hm,all⟩ := ((eventually_gt_atTop (0 : ℝ)).and large).exists
  have small := eventually_all.mpr fun c =>
    ((stars c).scale M hm).oriented exactArcs (all c hm) (((frames c).reads exactArcs).scale M hm)
  obtain ⟨δ,hd,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp small
  exact ⟨M,hm,δ,hd,fun _ hr hr' => h ⟨hr,hr'⟩⟩

end Db666.D2Geometry
