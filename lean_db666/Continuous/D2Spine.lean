import D2Planarization

/-!
# Polygonal spine of a cut

Retain the actual two arcs of the drawing. Reversing either stored edge
and concatenating them at the hub gives a simple polyline, with no choice
of projection.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

noncomputable section

def Polyline.reverse {f : I → Plane} (D : Polyline f) :
    Polyline (fun t => f (unitInterval.symm t)) where
  blocks := D.blocks.image fun u => (unitInterval.symm u.2, unitInterval.symm u.1)
  cover t := by
    obtain ⟨u, hu, hl, hr⟩ := D.cover (unitInterval.symm t)
    refine ⟨_, Finset.mem_image.mpr ⟨u,hu,rfl⟩, ?_⟩
    change unitInterval.symm u.2 ≤ t ∧ t ≤ unitInterval.symm u.1
    simpa using And.intro (unitInterval.symm_le_symm.mpr hr) (unitInterval.symm_le_symm.mpr hl)
  linear b hb := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨p,v,line⟩ := D.linear u hu
    refine ⟨p+v,-v,fun t ht => ?_⟩
    have sub : unitInterval.symm t ∈ Icc u.1 u.2 := by
      have h : unitInterval.symm u.2 ≤ t ∧ t ≤ unitInterval.symm u.1 := ht
      simpa using And.intro (unitInterval.symm_le_symm.mpr h.2) (unitInterval.symm_le_symm.mpr h.1)
    dsimp only
    rw [line _ sub]
    apply Prod.ext <;> simp <;> ring

private def halfTime (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) (t : I) : I :=
  ⟨((t : ℝ)+b)/2, by constructor <;> linarith [t.2.1,t.2.2,hb.1,hb.2]⟩

private theorem half_linear {f g : I → Plane} {a c : I}
    (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) (eq : ∀ t, g (halfTime b hb t) = f t)
    (h : LinearOn f a c) : LinearOn g (halfTime b hb a) (halfTime b hb c) := by
  obtain ⟨p,v,line⟩ := h
  refine ⟨(p.1 - b*v.1,p.2 - b*v.2),(2*v.1,2*v.2),fun z hz => ?_⟩
  have hl : (a : ℝ) ≤ 2*(z:ℝ)-b := by linarith [show ((a:ℝ)+b)/2 ≤ z from hz.1]
  have hr : 2*(z:ℝ)-b ≤ (c:ℝ) := by linarith [show (z:ℝ) ≤ ((c:ℝ)+b)/2 from hz.2]
  let t : I := ⟨2*(z:ℝ)-b,a.2.1.trans hl,hr.trans c.2.2⟩
  have e : halfTime b hb t = z := Subtype.ext (by simp [halfTime,t])
  rw [← e,eq,line t ⟨hl,hr⟩]
  apply Prod.ext <;> simp [halfTime] <;> ring

private def join {f g h : I → Plane} (F : Polyline f) (G : Polyline g)
    (l : ∀ t, h (halfTime 0 (left_mem_Icc.mpr zero_le_one) t) = f t)
    (r : ∀ t, h (halfTime 1 (right_mem_Icc.mpr zero_le_one) t) = g t) :
    Polyline h := by
  let a := halfTime 0 (left_mem_Icc.mpr zero_le_one)
  let b := halfTime 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨(F.blocks.image fun u => (a u.1,a u.2)) ∪
    (G.blocks.image fun u => (b u.1,b u.2)),?_,?_⟩
  · intro z
    rcases le_total (z:ℝ) (1/2) with hl | hr
    · let t : I := ⟨2*(z:ℝ), by constructor <;> linarith [z.2.1]⟩
      obtain ⟨u,hu,h₁,h₂⟩ := F.cover t
      refine ⟨_, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,hu,rfl⟩), ?_⟩
      change ((u.1:ℝ)+0)/2 ≤ (z:ℝ) ∧ (z:ℝ) ≤ ((u.2:ℝ)+0)/2
      constructor <;> linarith [show (u.1:ℝ) ≤ 2*(z:ℝ) from h₁, show 2*(z:ℝ) ≤ u.2 from h₂]
    · let t : I := ⟨2*(z:ℝ)-1, by constructor <;> linarith [z.2.2]⟩
      obtain ⟨u,hu,h₁,h₂⟩ := G.cover t
      refine ⟨_, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,hu,rfl⟩), ?_⟩
      change ((u.1:ℝ)+1)/2 ≤ (z:ℝ) ∧ (z:ℝ) ≤ ((u.2:ℝ)+1)/2
      constructor <;> linarith [show (u.1:ℝ) ≤ 2*(z:ℝ)-1 from h₁, show 2*(z:ℝ)-1 ≤ u.2 from h₂]
  · intro u hu
    rcases Finset.mem_union.mp hu with x | y
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp x
      exact half_linear _ _ l (F.linear _ hw)
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp y
      exact half_linear _ _ r (G.linear _ hw)

namespace PlanarDrawing

variable (D : PlanarDrawing P)

def proj (x : S.Point) : Plane := (D.ψ x).elim 0 id

theorem proj_edge (e : Fin G.numEdges) (t : I) : D.proj (P.edgePath e t) = D.path e t := by
  rw [proj, D.realize]
  rfl

def spine (c : Cut G) (t : I) : Plane := D.proj (cutPath P c t)

private def directed (e : Fin G.numEdges) (x y : Fin G.numVerts) (h : Ends G e x y) :
    Polyline (D.proj ∘ orientedPath P e x y h) := by
  unfold orientedPath
  split
  · have eq : (fun t => D.proj (P.edgePath e t)) = D.path e := funext (D.proj_edge e)
    change Polyline (fun t => D.proj (P.edgePath e t))
    rw [eq]
    exact D.poly e
  · have eq : (fun t => D.proj (P.edgePath e (unitInterval.symm t))) =
        (fun t => D.path e (unitInterval.symm t)) := funext fun t => D.proj_edge e _
    change Polyline (fun t => D.proj (P.edgePath e (unitInterval.symm t)))
    rw [eq]
    exact (D.poly e).reverse

def spine_poly (c : Cut G) : Polyline (D.spine c) := by
  apply join (D.directed _ _ _ c.ends1.symm) (D.directed _ _ _ c.ends2)
  · intro t
    unfold spine cutPath
    rw [Path.trans_apply]
    split
    · rw [Function.comp_apply]
      congr 2
      apply Subtype.ext
      simp [halfTime]
      ring
    · rename_i h
      exact (h (by simp [halfTime]; linarith [t.2.2])).elim
  · intro t
    unfold spine cutPath
    rw [Path.trans_apply]
    split
    · rename_i h
      have eq : t = 0 := Subtype.ext (by
        change (t:ℝ) = 0
        change ((t:ℝ)+1)/2 ≤ 1/2 at h
        linarith [t.2.1])
      have e : 2 * (halfTime 1 (right_mem_Icc.mpr zero_le_one) t : ℝ) = 1 := by
        simp [eq,halfTime]
      have one : ∀ h, (⟨2 * (halfTime 1 (right_mem_Icc.mpr zero_le_one) t : ℝ),h⟩ : I) = 1 :=
        fun _ => Subtype.ext e
      rw [one, Function.comp_apply, eq, Path.target, Path.source]
    · rw [Function.comp_apply]
      congr 2
      apply Subtype.ext
      simp [halfTime]
      ring

theorem spine_coe (c : Cut G) (t : I) :
    (D.spine c t : Sphere) = D.ψ (cutPath P c t) := by
  have mem : cutPath P c t ∈ range (P.edgePath c.e1) ∪ range (P.edgePath c.e2) := by
    rw [← (orientedPath_spec P c.e1 c.v1 c.u c.ends1.symm).2,
      ← (orientedPath_spec P c.e2 c.u c.v2 c.ends2).2, ← Path.trans_range]
    exact mem_range_self t
  rw [spine, proj]
  rcases mem with ⟨u,eq⟩ | ⟨u,eq⟩ <;> rw [← eq, D.realize] <;> rfl

theorem spine_continuous (c : Cut G) : Continuous (D.spine c) := by
  apply OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
  exact (D.ψ.continuous.comp (cutPath P c).continuous).congr fun t => (D.spine_coe c t).symm

theorem spine_injective (exactArcs : ExactArcs T) (c : Cut G) : Function.Injective (D.spine c) := by
  intro s t eq
  apply cutPath_injective P exactArcs c
  apply D.ψ.injective
  rw [← D.spine_coe, ← D.spine_coe, eq]

theorem spine_axis (exactArcs : ExactArcs T) (c : Cut G) (x : S.Point) :
    (∃ p ∈ range (D.spine c), D.ψ x = (p : Sphere)) ↔ c.OnPath T x := by
  change _ ↔ x ∈ {x | c.OnPath T x}
  rw [← cutPath_range P exactArcs]
  constructor
  · rintro ⟨_,⟨t,rfl⟩,eq⟩
    exact ⟨t,D.ψ.injective ((D.spine_coe c t).symm.trans eq.symm)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨_,mem_range_self t,(D.spine_coe c t).symm⟩

end PlanarDrawing

end
end Db666.D2Geometry
