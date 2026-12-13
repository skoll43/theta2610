import D2ArcSystem
import D2Tubes

/-!
# Gluing replacements on closed gaps

A replacement fixes each endpoint and has precisely the same equalities
of parameterized points as the original family. The overlap, continuity
and injectivity checks use the closed gaps, including degenerate stars.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

namespace ArcSystem

variable {E : Type} (A : ArcSystem E)

theorem Gap.node_end {A : ArcSystem E} (i : A.Gap) {t : I}
    (ht : t ∈ Icc i.a i.b) (node : t ∈ A.mesh i.e) : t = i.a ∨ t = i.b := by
  rcases i.end_or_open ht with l|r|o
  · exact .inl l
  · exact .inr r
  exact (i.seq.2.2.2 t node o).elim

structure Replacement where
  g : A.Gap → I → Plane
  first : ∀ i, g i i.a = A.f i.e i.a
  last : ∀ i, g i i.b = A.f i.e i.b
  cont : ∀ i, ContinuousOn (g i) (Icc i.a i.b)
  same : ∀ i j t u, t ∈ Icc i.a i.b → u ∈ Icc j.a j.b →
    (g i t = g j u ↔ A.f i.e t = A.f j.e u)

namespace Replacement

variable {A} (B : A.Replacement)

noncomputable def glue (e : E) (t : I) : Plane :=
  B.g (A.cover e t).choose t

theorem glue_at (i : A.Gap) {t : I} (ht : t ∈ Icc i.a i.b) :
    B.glue i.e t = B.g i t := by
  have h := (A.cover i.e t).choose_spec
  exact (B.same _ _ _ _ h.2 ht).mpr (congrArg (fun e => A.f e t) h.1.symm)

theorem at_mark (e : E) {t : I} (ht : t ∈ A.mesh e) : B.glue e t = A.f e t := by
  obtain ⟨i, rfl, mem⟩ := A.cover e t
  rw [B.glue_at i mem]
  rcases i.node_end mem ht with rfl|rfl
  · exact B.first i
  · exact B.last i

theorem glue_same (e d : E) (t u : I) :
    B.glue e t = B.glue d u ↔ A.f e t = A.f d u := by
  obtain ⟨i,rfl,ht⟩ := A.cover e t
  obtain ⟨j,rfl,hu⟩ := A.cover d u
  rw [B.glue_at i ht,B.glue_at j hu,B.same _ _ _ _ ht hu]

theorem continuous [Finite E] (e : E) : Continuous (B.glue e) := by
  apply continuous_on_pieces (s := fun i : A.Gap => {t | i.At e t}) _ (A.cover e)
  · intro i
    by_cases he : e = i.e
    · subst e
      refine ContinuousOn.congr (s := {t | i.At i.e t}) (f := B.g i)
        ?_ (fun _ h => B.glue_at i h.2)
      exact (B.cont i).mono (fun _ h => h.2)
    simp [Gap.At,he]
  · intro i
    by_cases he : e = i.e
    · simpa only [Gap.At,he,true_and,ofPred_mem_eq] using
        (show IsClosed (Icc i.a i.b) from isClosed_Icc)
    simp [Gap.At,he]

noncomputable def system [Finite E] : ArcSystem E where
  f := B.glue
  mesh := A.mesh
  zero := A.zero
  one := A.one
  cont := B.continuous
  inj e t u eq := A.inj e ((B.glue_same e e t u).mp eq)
  hit ne eq := A.hit ne ((B.glue_same _ _ _ _).mp eq)

/-- A germ holds globally when it holds along each closed gap containing
the point. Gaps missing it can all be excluded at once. -/
theorem local_glue [Finite E] (e : E) (t : I) (Q : I → Plane → Prop)
    (h : ∀ i : A.Gap, i.At e t →
      ∀ᶠ z in 𝓝 t, z ∈ Icc i.a i.b → Q z (B.g i z)) :
    ∀ᶠ z in 𝓝 t, Q z (B.glue e z) := by
  have all : ∀ᶠ z in 𝓝 t, ∀ i : A.Gap, i.At e z → Q z (B.g i z) := by
    apply eventually_all.mpr
    intro i
    by_cases he : e = i.e
    · by_cases ht : t ∈ Icc i.a i.b
      · filter_upwards [h i ⟨he,ht⟩] with z hz hz' using hz hz'.2
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with z hz hz'
      exact (hz hz'.2).elim
    exact Eventually.of_forall fun _ hz => (he hz.1).elim
  filter_upwards [all] with z hz
  obtain ⟨i,rfl,mem⟩ := A.cover e z
  rw [B.glue_at i mem]
  exact hz i ⟨rfl,mem⟩

def Piecewise : Prop :=
  ∀ i : A.Gap, ∃ s : Finset (I × I),
    (∀ t ∈ Icc i.a i.b, ∃ p ∈ s, t ∈ Icc p.1 p.2) ∧
      ∀ p ∈ s, i.a ≤ p.1 ∧ p.2 ≤ i.b ∧ LinearOn (B.g i) p.1 p.2

theorem polygonal [Finite E] (h : B.Piecewise) (e : E) : Nonempty (Polyline (B.glue e)) := by
  classical
  let _ := Fintype.ofFinite A.Gap
  choose s cov lin using h
  let pieces := Finset.univ.filter (fun i : A.Gap => e = i.e)
  refine ⟨⟨pieces.biUnion s,?_,?_⟩⟩
  · intro t
    obtain ⟨i,he,ht⟩ := A.cover e t
    obtain ⟨p,hp,mem⟩ := cov i t ht
    exact ⟨p,Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,hp⟩,mem⟩
  · intro p hp
    obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨a,b,x,v,l⟩ := lin i p mem
    rw [(Finset.mem_filter.mp hi).2]
    exact ⟨x,v,fun z hz => (B.glue_at i (Icc_subset_Icc a b hz)).trans (l z hz)⟩

end Replacement
end ArcSystem
end Db666.D2Geometry
