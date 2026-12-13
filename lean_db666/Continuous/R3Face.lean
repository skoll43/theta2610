import R3Jordan

/-!
# The side of a free triangle that is available for replacement

Only the open-region part of the Jordan theorem is used. In a plane
chart either side could be the unoccupied one. In particular one
cannot simply choose the bounded component.
-/

open Set

namespace Db666.R3

open D2Plane D2Geometry ContinuousCrossingOrder Theta2610Encoder

def Separation : Prop :=
  ∀ γ : ℝ → Plane, Continuous γ → Function.Periodic γ 1 → InjOn γ (Ico 0 1) →
    ∃ U V : Set Plane, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ U ∪ V = (range γ)ᶜ ∧ frontier U = range γ ∧ frontier V = range γ

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable (A : PlaneFamily P) {t : Triple}
variable {sg : Edge → Edge → Bool} {hs : ∀ e x, Cross e x → sg e x = !(sg x e)}

structure EmptySide (A : PlaneFamily P) {t : Triple} (ok : t.Valid)
    (U V : Set Plane) : Prop where
  open_left : IsOpen U
  open_right : IsOpen V
  connected_left : IsConnected U
  connected_right : IsConnected V
  disjoint : Disjoint U V
  cover : U ∪ V = (triangle A ok)ᶜ
  left : frontier U = triangle A ok
  right : frontier V = triangle A ok
  avoids : Disjoint U (drawing A)
  remainder : drawing A \ triangle A ok ⊆ V
  boundary_only : closure U ∩ drawing A = triangle A ok

theorem triangle_subset (ok : t.Valid) : triangle A ok ⊆ drawing A := by
  rintro z ((ha|hb)|hc)
  · exact mem_iUnion.mpr ⟨t.a,image_subset_range _ _ ha⟩
  · exact mem_iUnion.mpr ⟨t.b,image_subset_range _ _ hb⟩
  · exact mem_iUnion.mpr ⟨t.c,image_subset_range _ _ hc⟩

private theorem empty_of_right (ok : t.Valid) {U V : Set Plane}
    (ou : IsOpen U) (ov : IsOpen V) (cu : IsConnected U) (cv : IsConnected V)
    (d : Disjoint U V) (cover : U ∪ V = (triangle A ok)ᶜ)
    (left : frontier U = triangle A ok) (right : frontier V = triangle A ok)
    (sub : drawing A \ triangle A ok ⊆ V) : EmptySide A ok U V := by
  have off : Disjoint U (drawing A) := by
    refine disjoint_left.mpr fun z hu hz => disjoint_left.mp d hu (sub ⟨hz,?_⟩)
    exact (show U ⊆ (triangle A ok)ᶜ from cover ▸ subset_union_left) hu
  refine ⟨ou,ov,cu,cv,d,cover,left,right,off,sub,?_⟩
  rw [ou.frontier_eq] at left
  exact Subset.antisymm
    (fun _ h => left ▸ (show _ ∈ closure U \ U from ⟨h.1,fun hu => disjoint_left.mp off hu h.2⟩))
    (subset_inter (left ▸ sdiff_subset) (triangle_subset A ok))

theorem empty_side (sep : Separation) (ex : ExactArcs T) (ok : t.Valid)
    (free : Free (P.toCrossingPattern sg hs) t) : ∃ U V, EmptySide A ok U V := by
  obtain ⟨γ,ct,per,inj,img⟩ := triangle_jordan A ex ok
  obtain ⟨U,V,ou,ov,cu,cv,d,cov,left,right⟩ := sep γ ct per inj
  rw [img] at cov left right
  have sub : drawing A \ triangle A ok ⊆ U ∪ V := by
    rw [cov]
    exact sdiff_subset_compl _ _
  have conn := (residual_connected A ex ok free).isPreconnected
  by_cases h : drawing A \ triangle A ok ⊆ V
  · exact ⟨U,V,empty_of_right A ok ou ov cu cv d cov left right h⟩
  have other : drawing A \ triangle A ok ⊆ U := by
    intro z hz
    by_contra hu
    obtain ⟨w,hw,hv⟩ := not_subset.mp h
    obtain ⟨_,_,u,v⟩ := conn U V ou ov sub ⟨w,hw,(sub hw).resolve_right hv⟩
      ⟨z,hz,(sub hz).resolve_left hu⟩
    exact disjoint_left.mp d u v
  exact ⟨V,U,empty_of_right A ok ov ou cv cu d.symm ((union_comm ..).trans cov) right left other⟩

end Db666.R3
