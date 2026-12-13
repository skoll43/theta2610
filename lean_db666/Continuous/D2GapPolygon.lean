import D2Assembly
import D2Splice
import D2OpenArc

/-!
# Simultaneous polygonal replacement away from the marks

Each middle arc is compact and avoids the rest of the system. Build
a polygonal connection in its own open neighbourhood, trim it against
the two remaining straight stubs, and glue the resulting simple pieces.
The new drawing agrees with the old one on a neighbourhood of every mark.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

namespace ArcSystem

variable {E : Type} {A : ArcSystem E}

theorem Gap.end_of_meet (i : A.Gap) {j : A.Gap} (ne : i ≠ j) {t u : I}
    (ht : t ∈ Icc i.a i.b) (hu : u ∈ Icc j.a j.b) (eq : A.f i.e t = A.f j.e u) :
    t = i.a ∨ t = i.b := by
  rcases i.end_or_open ht with ha|hb|h
  · exact .inl ha
  · exact .inr hb
  exact (i.excludes h (eq.symm ▸ i.other ne hu)).elim

private theorem Trim.inside {i : A.Gap} (C : A.Trim i) {t : I} (ht : t ∈ Icc C.l C.r) :
    t ∈ Ioo i.a i.b := ⟨C.al.trans_le ht.1,ht.2.trans_lt C.rb⟩

theorem polygonize [Finite E] (A : ArcSystem E)
    (tips : ∀ i : A.Gap, Nonempty (A.Trim i)) (W : A.Gap → Set Plane)
    (op : ∀ i, IsOpen (W i)) (mem : ∀ i, ∀ t ∈ Icc i.a i.b, A.f i.e t ∈ W i) :
    ∃ B : A.Replacement, B.Piecewise ∧
      (∀ e, ∀ t ∈ A.mesh e, B.glue e =ᶠ[𝓝 t] A.f e) ∧
      ∀ i : A.Gap, ∀ t ∈ Icc i.a i.b, B.glue i.e t ∈ W i := by
  classical
  let C := fun i => (tips i).some
  let K := fun i : A.Gap => A.f i.e '' Icc (C i).l (C i).r
  have avoids (i : A.Gap) : Disjoint (K i) i.forbidden := by
    rw [disjoint_left]
    rintro _ ⟨t,ht,rfl⟩
    exact i.excludes ((C i).inside ht)
  have apart (i j : A.Gap) (ne : i ≠ j) : Disjoint (K i) (K j) := by
    apply (avoids i).mono_right
    rintro _ ⟨t,ht,rfl⟩
    exact i.other ne (Ioo_subset_Icc_self ((C j).inside ht))
  obtain ⟨U,uo,sub,away,pair⟩ := disjoint_tubes (K := K) (B := Gap.forbidden)
    (fun i => isCompact_Icc.image (A.cont i.e)) (fun i => i.compact_forbidden) avoids apart
  have build (i : A.Gap) :
      ∃ g : I → Plane, ContinuousOn g (Icc i.a i.b) ∧ InjOn g (Icc i.a i.b) ∧
        (∃ L R : I, i.a < L ∧ L < R ∧ R < i.b ∧
          EqOn g (A.f i.e) (Icc i.a L) ∧ EqOn g (A.f i.e) (Icc R i.b)) ∧
        (∀ t ∈ Icc i.a i.b, g t = A.f i.e t ∨ g t ∈ U i ∩ W i) ∧
        (∃ s : Finset (I × I), (∀ t ∈ Icc i.a i.b, ∃ p ∈ s, t ∈ Icc p.1 p.2) ∧
          ∀ p ∈ s, i.a ≤ p.1 ∧ p.2 ≤ i.b ∧ LinearOn g p.1 p.2) := by
    have inside : ∀ t ∈ Icc (C i).l (C i).r, A.f i.e t ∈ U i ∩ W i :=
      fun t ht => ⟨sub i ⟨t,ht,rfl⟩,mem i t (Ioo_subset_Icc_self ((C i).inside ht))⟩
    obtain ⟨q,cq,iq,pq,ql,qr,qu⟩ := polygonal_arc ((uo i).inter (op i))
      (A.cont i.e) (C i).lr inside (fun eq => (C i).lr.ne (A.inj i.e eq))
    have protect {t : I} (h : t ∉ Ioo i.a i.b) : A.f i.e t ∉ U i ∩ W i :=
      fun h' => disjoint_left.mp (away i) h'.1 (i.boundary h)
    exact splice_arc (A.cont i.e) (A.inj i.e) (C i).al (C i).lr (C i).rb
      (C i).left (C i).right (protect (by simp)) (protect (by simp)) cq iq pq ql qr qu
  choose g ct inj germ range blocks using build
  have first (i : A.Gap) : g i i.a = A.f i.e i.a := by
    obtain ⟨_,_,al,_,_,l,_⟩ := germ i
    exact l (left_mem_Icc.mpr al.le)
  have last (i : A.Gap) : g i i.b = A.f i.e i.b := by
    obtain ⟨_,_,_,_,rb,_,r⟩ := germ i
    exact r (right_mem_Icc.mpr rb.le)
  have fixed (i : A.Gap) {t : I} (h : t = i.a ∨ t = i.b) : g i t = A.f i.e t := by
    rcases h with rfl|rfl
    · exact first i
    · exact last i
  have same (i j : A.Gap) (t u : I) (ht : t ∈ Icc i.a i.b) (hu : u ∈ Icc j.a j.b) :
      g i t = g j u ↔ A.f i.e t = A.f j.e u := by
    by_cases ne : i = j
    · subst j
      exact ⟨fun eq => congrArg _ (inj i ht hu eq), fun eq => congrArg _ (A.inj _ eq)⟩
    have rev : j ≠ i := Ne.symm ne
    constructor
    · intro eq
      rcases range i t ht with left | left <;> rcases range j u hu with right | right
      · exact left.symm.trans (eq.trans right)
      · exact (disjoint_left.mp (away j) right.1
          ((left.symm.trans eq) ▸ j.other rev ht)).elim
      · exact (disjoint_left.mp (away i) left.1
          ((eq.trans right).symm ▸ i.other ne hu)).elim
      · exact (disjoint_left.mp (pair i j ne) left.1 (eq.symm ▸ right.1)).elim
    · intro eq
      rw [fixed i (i.end_of_meet ne ht hu eq),fixed j (j.end_of_meet rev hu ht eq.symm),eq]
  let B : A.Replacement := ⟨g,first,last,ct,same⟩
  refine ⟨B,blocks,?_,?_⟩
  · intro e t ht
    apply B.local_glue e t (fun z y => y = A.f e z)
    rintro i ⟨rfl,h⟩
    obtain ⟨L,R,al,_,rb,left,right⟩ := germ i
    rcases i.node_end h ht with rfl|rfl
    · filter_upwards [Iio_mem_nhds al] with z hz hz' using left ⟨hz'.1,le_of_lt hz⟩
    · filter_upwards [Ioi_mem_nhds rb] with z hz hz' using right ⟨le_of_lt hz,hz'.2⟩
  · intro i t ht
    rw [B.glue_at i ht]
    rcases range i t ht with h|h
    · change g i t ∈ W i
      rw [h]
      exact mem i t ht
    exact h.2

end ArcSystem
end Db666.D2Geometry
