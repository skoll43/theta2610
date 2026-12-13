import TEvents
import TTrace
import TContacts
import TVertex
import TFlip
import TSeparation

/-!
# Parity from an initial vertex or germ to a head or shared crossing

The endpoints are outside the outline. All outline contacts in the
closed trace interval are exactly the distinct, strictly internal
events counted by the parity equation.
-/

open Set
open scoped unitInterval

namespace Db666.ThetaT

open D2Plane D2Geometry SphereReduction Theta2610Encoder R3

variable {U : Drawing} (A : Chart U) {t : Shape} {e : Edge} {stop : Option Edge}

theorem source_off (ht : t.Good) (he : t.Outside e) :
    A.path e (sourceTime U t e) ∉ t.outline A := by
  unfold sourceTime
  split
  · intro hit
    obtain ⟨s,hs,_,eq⟩ := (outline_iff A ht he (early_spec U e).1).mp hit
    exact ((early_spec U e).2 _ (used_cross hs)).ne eq
  · rename_i hv
    exact vertex_off A ht hv ((Concrete.parameters U).edgePath e).source

theorem stop_off (ht : t.Good) (he : t.Outside e) (target : t.Target e stop) :
    A.path e (stopTime U e stop) ∉ t.outline A := by
  cases stop with
  | none => exact vertex_off A ht target ((Concrete.parameters U).edgePath e).target
  | some f =>
    intro hit
    obtain ⟨s,hs,_,eq⟩ := (outline_iff A ht he (param_interior U target.2)).mp hit
    exact axis_outside target.1 (List.mem_filter.mp hs).1
      (param_inj (used_cross hs) target.2 eq.symm)

theorem trace_contact (ht : t.Good) (he : t.Outside e) (target : t.Target e stop)
    {x : I} (hx : x ∈ Icc (sourceTime U t e) (stopTime U e stop)) :
    A.path e x ∈ t.outline A ↔ x ∈ events U t e stop := by
  constructor
  · intro hit
    have start := hx.1.lt_of_ne (fun eq => source_off A ht he (eq.symm ▸ hit))
    have finish := hx.2.lt_of_ne (fun eq => stop_off A ht he target (eq ▸ hit))
    have mid : x ∈ Ioo (0 : I) 1 :=
      ⟨unitInterval.nonneg'.trans_lt start,finish.trans_le unitInterval.le_one'⟩
    obtain ⟨s,hs,hi,eq⟩ := (outline_iff A ht he mid).mp hit
    exact (event_iff target).mpr ⟨s,hs,hi,eq,finish⟩
  · intro mem
    obtain ⟨s,hs,hi,rfl,_⟩ := (event_iff target).mp mem
    exact (outline_iff A ht he (param_interior U (used_cross hs))).mpr ⟨s,hs,hi,rfl⟩

theorem path_parity (ht : t.Good) (he : t.Outside e) (target : t.Target e stop)
    {L R : Set Plane} (reg : Regions (t.outline A) L R) :
    (paint L (A.path e (sourceTime U t e)) ^^ paint L (A.path e (stopTime U e stop))) =
      decide (count U e stop (t.used e) % 2 = 1) := by
  rw [← events_length]
  refine trace_parity (fun x => paint L (A.path e x)) (source_lt_stop U target) _
    (events_nodup U ht e stop) ?_ ?_ ?_
  · intro x hx
    obtain ⟨s,hs,_,rfl,lt⟩ := (event_iff target).mp hx
    exact ⟨source_before U t (used_cross hs),lt⟩
  · intro l r al lr rb clear
    refine reg.constant (A.continuous e) lr ?_
    intro x hx hit
    exact clear x ((trace_contact A ht he target
      ⟨al.trans hx.1,hx.2.trans rb⟩).mp hit) hx
  · intro x hx l r _ lx xr _
    obtain ⟨s,hs,hi,rfl,_⟩ := (event_iff target).mp hx
    have near := outline_near A ht he hs hi
    have cross := used_cross hs
    rw [param_eq U cross] at lx xr near ⊢
    obtain ⟨u,hu,v,hv,ne⟩ := local_flip A cross near reg.ol reg.orr reg.disjoint
      reg.cover reg.left reg.right lx xr
    exact ⟨u,hu,v,hv,fun eq => ne (paint_iff.mp eq)⟩

end Db666.ThetaT
