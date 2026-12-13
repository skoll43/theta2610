import D2Mesh

/-!
# A finite system of arcs with prescribed nodes

Two different edges can only meet at marked parameters. This file treats
the gaps between successive marks, independently of the graph encoding.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

structure ArcSystem (E : Type) where
  f : E → I → Plane
  mesh : E → Finset I
  zero : ∀ e, 0 ∈ mesh e
  one : ∀ e, 1 ∈ mesh e
  cont : ∀ e, Continuous (f e)
  inj : ∀ e, Function.Injective (f e)
  hit : ∀ {e d t u}, e ≠ d → f e t = f d u → t ∈ mesh e

namespace ArcSystem

variable {E : Type} (A : ArcSystem E)

structure Gap where
  e : E
  a : I
  b : I
  seq : Consecutive (A.mesh e) a b

namespace Gap

variable {A} (i : A.Gap)

theorem lt : i.a < i.b := i.seq.2.2.1

theorem ext {j : A.Gap} (e : i.e = j.e) (a : i.a = j.a) (b : i.b = j.b) : i = j := by
  cases i
  cases j
  simp_all

instance [Finite E] : Finite A.Gap := by
  let F : A.Gap → Σ e, ↥(A.mesh e) × ↥(A.mesh e) :=
    fun j => ⟨j.e, ⟨j.a,j.seq.1⟩, ⟨j.b,j.seq.2.1⟩⟩
  let R : (Σ e, ↥(A.mesh e) × ↥(A.mesh e)) → E × I × I :=
    fun x => (x.1,x.2.1,x.2.2)
  apply Finite.of_injective F
  intro j k h
  have eq : (j.e,j.a,j.b) = (k.e,k.a,k.b) := congrArg R h
  simp only [Prod.mk.injEq] at eq
  exact j.ext eq.1 eq.2.1 eq.2.2

def At (e : E) (t : I) : Prop := e = i.e ∧ t ∈ Icc i.a i.b

theorem end_or_open {t : I} (h : t ∈ Icc i.a i.b) :
    t = i.a ∨ t = i.b ∨ t ∈ Ioo i.a i.b := by
  rcases h.1.eq_or_lt with ha|ha
  · exact .inl ha.symm
  rcases h.2.eq_or_lt with hb|hb
  · exact .inr (.inl hb)
  exact .inr (.inr ⟨ha,hb⟩)

theorem unique {j : A.Gap} {t : I} (ht : t ∈ Ioo i.a i.b) (h : j.At i.e t) :
    i = j := by
  have s : Consecutive (A.mesh i.e) j.a j.b := h.1.symm ▸ j.seq
  obtain ⟨a,b⟩ := i.seq.unique s ht h.2
  exact i.ext h.1 a b

/-- The forbidden set for the replacement of one gap includes its endpoints,
all other edges, and the rest of its own edge. -/
def forbidden : Set Plane :=
  ⋃ d, A.f d '' {t | i.e ≠ d ∨ t ∉ Ioo i.a i.b}

theorem compact_forbidden [Finite E] : IsCompact i.forbidden := by
  apply isCompact_iUnion
  intro d
  apply IsCompact.image _ (A.cont d)
  by_cases h : i.e = d
  · simp only [h, ne_eq, not_true_eq_false, false_or]
    exact isOpen_Ioo.isClosed_compl.isCompact
  · simp [h, isCompact_univ]

theorem excludes {t : I} (ht : t ∈ Ioo i.a i.b) : A.f i.e t ∉ i.forbidden := by
  intro h
  obtain ⟨d,u,hu,eq⟩ := mem_iUnion.mp h
  rcases hu with ne | out
  · exact i.seq.2.2.2 _ (A.hit ne eq.symm) ht
  by_cases he : i.e = d
  · subst d
    exact out ((A.inj _ eq).symm ▸ ht)
  exact i.seq.2.2.2 _ (A.hit he eq.symm) ht

theorem boundary {t : I} (h : t ∉ Ioo i.a i.b) : A.f i.e t ∈ i.forbidden :=
  mem_iUnion.mpr ⟨i.e,t,Or.inr h,rfl⟩

theorem other {j : A.Gap} (ne : i ≠ j) {t : I} (ht : t ∈ Icc j.a j.b) :
    A.f j.e t ∈ i.forbidden :=
  mem_iUnion.mpr ⟨j.e,t,or_iff_not_imp_left.mpr (fun h ht' =>
    ne (i.unique ht' ⟨not_ne_iff.mp h,ht⟩)),rfl⟩

end Gap

theorem cover (e : E) (t : I) : ∃ i : A.Gap, i.At e t := by
  obtain ⟨a,b,h,ht⟩ := mesh_cover (A.zero e) (A.one e) t
  exact ⟨⟨e,a,b,h⟩,rfl,ht⟩

/-- Only the behavior at finitely many marks is prescribed. -/
def FlatAtMarks : Prop :=
  ∀ e, ∀ t ∈ A.mesh e, ∃ p v : Plane, ∀ᶠ z in 𝓝 t,
    A.f e z = (p.1 + (z : ℝ)*v.1,p.2 + (z : ℝ)*v.2)

structure Trim (i : A.Gap) where
  l : I
  r : I
  al : i.a < l
  lr : l < r
  rb : r < i.b
  left : LinearOn (A.f i.e) i.a l
  right : LinearOn (A.f i.e) r i.b

theorem trims (h : A.FlatAtMarks) (i : A.Gap) : Nonempty (A.Trim i) := by
  obtain ⟨m,am,mb⟩ := exists_between i.lt
  obtain ⟨p,v,left⟩ := h i.e i.a i.seq.1
  obtain ⟨q,w,right⟩ := h i.e i.b i.seq.2.1
  obtain ⟨l,al,sub⟩ := exists_Ico_subset_of_mem_nhds left ⟨m,am⟩
  obtain ⟨r,rb,sub'⟩ := exists_Ioc_subset_of_mem_nhds right ⟨m,mb⟩
  obtain ⟨L,aL,Lm⟩ := exists_between (lt_min al am)
  obtain ⟨R,mR,Rb⟩ := exists_between (max_lt rb mb)
  refine ⟨⟨L,R,aL,(Lm.trans_le (min_le_right ..)).trans
    ((le_max_right ..).trans_lt mR),Rb,⟨p,v,?_⟩,⟨q,w,?_⟩⟩⟩
  · exact fun _ hz => sub ⟨hz.1,hz.2.trans_lt (Lm.trans_le (min_le_left ..))⟩
  · exact fun _ hz => sub' ⟨((le_max_left ..).trans_lt mR).trans_le hz.1,hz.2⟩

end ArcSystem
end Db666.D2Geometry
