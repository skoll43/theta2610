import D2Eight
import D2CornerPorts

/-!
# Location of the actual boundary intersections

The cones at the three vertices control which stretch contains the
terminal port. The cone inequalities are weak, so the conclusion allows
a seam point. At an interior crossing the bank is open. No identification
of the cyclic orientation of a vertex chart with a graph rotation is made.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

/-- Local restrictions on directions at the three vertices of the path. -/
structure Cones (g : I → Sphere) (t : I) : Prop where
  left : g t = ((-1, 0) : Plane) →
    ∀ᶠ z in 𝓝 t, ∃ dx dy : ℝ, g z = ((-1 + dx, dy) : Plane) ∧ dx ≤ |dy|
  right : g t = ((1, 0) : Plane) →
    ∀ᶠ z in 𝓝 t, ∃ dx dy : ℝ, g z = ((1 + dx, dy) : Plane) ∧ -dx ≤ |dy|
  hub : g t = ((0, 0) : Plane) →
    ∀ᶠ z in 𝓝 t, ∃ dx dy : ℝ, g z = ((dx, dy) : Plane) ∧ |dx| ≤ |dy|

def Straight.Fits (A : Straight P c) : Prop :=
  ∀ e, c.Residual e → ∀ t, c.OnPath T (P.edgePath e t) →
    Cones (A.φ ∘ P.edgePath e) t

/-- A port is on the cap, the hub sector, or one of the two open
banks corresponding to its contact. -/
def Location (A : Straight P c) (r : ℝ) (p z : S.Point) : Prop :=
  (p = T.vertexPos c.v1 ∧ A.φ z ∈ stretch r 7) ∨
  (p = T.vertexPos c.v2 ∧ A.φ z ∈ stretch r 3) ∨
  (p = T.vertexPos c.u ∧ (A.φ z ∈ stretch r 1 ∨ A.φ z ∈ stretch r 5)) ∨
  (∃ x ∈ Ioo (-1 : ℝ) 0 ∪ Ioo 0 1, A.φ p = ((x, (0 : ℝ)) : Plane) ∧
    ∃ q, BankPort x r q (A.φ z))

private theorem Straight.pointwise (A : Straight P c) (exactArcs : ExactArcs T)
    (fit : A.Fits) (e : Fin G.numEdges) (he : c.Residual e) (t : I)
    (ht : c.OnPath T (P.edgePath e t)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, Piece (height ∘ A.φ ∘ P.edgePath e) r t a b →
      ∀ z ∈ Icc a b, height (A.φ (P.edgePath e z)) = r →
        Location A r (P.edgePath e t) (P.edgePath e z) := by
  let g := A.φ ∘ P.edgePath e
  have rise : LocalRise (height ∘ g) t := radial_rise (A.radial e he t ht)
  have cones := fit e he t ht
  obtain ⟨x, hx, eq⟩ := (height_eq_zero _).mp (((A.chart exactArcs).axis _).mpr ht)
  change g t = ((x, (0 : ℝ)) : Plane) at eq
  by_cases left : x = -1
  · subst x
    have whereAt := left_corner_ports rise eq (cones.left eq)
    filter_upwards [whereAt] with r h a b j z hz lev
    exact .inl ⟨A.φ.injective (eq.trans A.vertices.1.symm), h a b j z hz lev⟩
  by_cases right : x = 1
  · subst x
    have whereAt := right_corner_ports rise eq (cones.right eq)
    filter_upwards [whereAt] with r h a b j z hz lev
    exact .inr (.inl ⟨A.φ.injective (eq.trans A.vertices.2.2.symm), h a b j z hz lev⟩)
  by_cases hub : x = 0
  · subst x
    have whereAt := hub_corner_ports rise eq (cones.hub eq)
    filter_upwards [whereAt] with r h a b j z hz lev
    exact .inr (.inr (.inl ⟨A.φ.injective (eq.trans A.vertices.2.1.symm), h a b j z hz lev⟩))
  have mid : x ∈ Ioo (-1 : ℝ) 0 ∪ Ioo 0 1 :=
    (lt_or_gt_of_ne hub).imp (fun h => ⟨hx.1.lt_of_ne (Ne.symm left), h⟩)
      (fun h => ⟨h, hx.2.lt_of_ne right⟩)
  have cont : Continuous g := A.φ.continuous.comp (P.edgePath e).continuous
  filter_upwards [piece_port cont.continuousAt eq mid rise univ_mem] with r h a b j z hz lev
  obtain ⟨q, _, hq⟩ := h a b j z hz lev
  exact .inr (.inr (.inr ⟨x, mid, eq, q, hq⟩))

/-- For every piece and every one of its ports, at a common radius. -/
def Marked (A : Straight P c) (r : ℝ) : Prop :=
  ∀ e, c.Residual e → ∀ t, c.OnPath T (P.edgePath e t) →
    ∀ a b, Piece (height ∘ A.φ ∘ P.edgePath e) r t a b →
      ∀ z ∈ Icc a b, height (A.φ (P.edgePath e z)) = r →
        Location A r (P.edgePath e t) (P.edgePath e z)

theorem Straight.marked (A : Straight P c) (exactArcs : ExactArcs T) (fit : A.Fits) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Marked A r := by
  unfold Marked
  apply eventually_all.mpr
  intro e
  by_cases he : c.Residual e
  · obtain ⟨p, q, h, _⟩ := c.encounters T he
    have finite : {t | c.OnPath T (P.edgePath e t)}.Finite := by
      apply (((finite_singleton q).insert p).preimage (P.injective e).injOn).subset
      intro t ht
      exact (h _).mp ⟨(range_iff P exactArcs e _).mp ⟨t, rfl⟩, ht⟩
    exact ((eventually_all_finite finite).mpr
      (fun t ht => A.pointwise exactArcs fit e he t ht)).mono (fun _ h _ => h)
  · exact Eventually.of_forall fun _ h => (he h).elim

/-- Every intersection of a residual edge with the common frontier is
accounted for by a marked interval. -/
theorem Marked.all_ports {A : Straight P c} {r : ℝ} (marked : Marked A r)
    (disk : CutDisk P c A.φ r) (e : Fin G.numEdges) (he : c.Residual e)
    (z : I) (hz : P.edgePath e z ∈ frontier {p | r ≤ (height ∘ A.φ) p}) :
    ∃ t, c.OnPath T (P.edgePath e t) ∧ Location A r (P.edgePath e t) (P.edgePath e z) := by
  rw [disk.adapted.disks.frontier_out] at hz
  change height (A.φ (P.edgePath e z)) = r at hz
  by_cases hu : Incident G e c.u
  · obtain ⟨t, a, b, ht, part, inside, _⟩ := disk.adapted.legs e he hu
    have on : c.OnPath T (P.edgePath e t) := by
      rw [ht, c.vertex_on_path]
      exact .inl rfl
    exact ⟨t, on, marked e he t on a b part z ((inside z).mp hz.le) hz⟩
  obtain ⟨x, y, a, b, l, d, pair, code, _⟩ := disk.adapted.chords e he hu
  rcases (pair.sublevel z).mp hz.le with h | h
  · have on : c.OnPath T (P.edgePath e x) := .inl (((code.first.unique _).mpr rfl).2)
    exact ⟨x, on, marked e he x on a b pair.first z h hz⟩
  · have on : c.OnPath T (P.edgePath e y) := .inr (((code.second.unique _).mpr rfl).2)
    exact ⟨y, on, marked e he y on l d pair.second z h hz⟩

theorem Straight.marked_cut (A : Straight P c) (exactArcs : ExactArcs T) (fit : A.Fits) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r, 0 < r → r ≤ δ → CutDisk P c A.φ r ∧ Marked A r := by
  have both := ((A.chart exactArcs).small_cuts exactArcs).and (A.marked exactArcs fit)
  obtain ⟨δ, hd, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp both
  exact ⟨δ, hd, fun _ hr hr' => h ⟨hr, hr'⟩⟩

end Db666.D2Geometry
