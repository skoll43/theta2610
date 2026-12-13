import KSwitch
import Db666Verify.KIntersection

/-!
# K2. The first and last changes of side

A segment from an extreme event to the adjacent port contains no further
crossing. The exterior tripod reads its side in the same orientation as
the two open-arc queries in the encoder.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Edge} {r : ℝ}
variable {C : CrossBlocks D} {fn : Assign}

namespace KChord

variable (L M : KChord D e r)

theorem ports_ne (v : L.first.v ≠ M.first.v) (a b : Bool) : L.pick a ≠ M.pick b :=
  fun eq => v ((L.pick_vertex a).symm.trans ((congrArg KPortAt.v eq).trans (M.pick_vertex b)))

theorem ends_ne : L.first ≠ L.last := fun eq => L.ne (congrArg KPortAt.f eq)

theorem slot_ne (C : CrossBlocks D) {x y : KPortAt D e r} (ne : x ≠ y) :
    (x.code C).slot ≠ (y.code C).slot :=
  KPortOrder.slot_ne ((KPortAt.code_injective C).ne ne)

noncomputable def boundary (C : CrossBlocks D) (v : L.first.v ≠ M.first.v) :
    KIntersection.Boundary where
  length := 72
  p1 := (L.first.code C).slot
  p2 := (L.last.code C).slot
  q1 := (M.first.code C).slot
  q2 := (M.last.code C).slot
  distinct := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨⟨slot_ne C L.ends_ne,slot_ne C (L.ports_ne M v true true),
      slot_ne C (L.ports_ne M v true false)⟩,
      ⟨slot_ne C (L.ports_ne M v false true),slot_ne C (L.ports_ne M v false false)⟩,
      slot_ne C M.ends_ne,not_false,List.nodup_nil⟩

noncomputable def indicator (C : CrossBlocks D) (b : Bool) :=
  cwStrictBetween 72 (L.first.code C).slot.val (M.pick (!b) |>.code C).slot.val
    (L.last.code C).slot.val

private theorem path_port (b : Bool) : L.path (if b then 1 else 0) = (L.pick (!b)).point := by
  cases b
  · exact L.path_start
  · exact L.path_end

variable (ex : ExactArcs T) (v : L.first.v ≠ M.first.v)
    (B : D.KAdapted e r) (poles : D.Poles) (keep : Agrees 1939 C.bandPrimary fn)
include ex v B poles keep

theorem end_side {s : Bool × Bool} (h : L.active M fn s) (b : Bool)
    (clear : ∀ a, L.active M fn a → L.time M a ∉ uIcc (L.time M s) (if b then 1 else 0) ∨
      L.time M a = L.time M s) :
    L.indicator M C b = true ↔ L.positive M C s ≠ b := by
  obtain ⟨A⟩ := B.chart
  obtain ⟨hit,left,right⟩ := L.at_times M ex v B keep h
  obtain ⟨hi,di,fi⟩ := L.directions M B ex C (s := s) h.1 left
  obtain ⟨ht,dt,ft⟩ := L.directions_swap M B ex C (s := s) h.1 right
  let endTime : I := if b then 1 else 0
  have ne : L.time M s ≠ endTime := by cases b; exact ht.1.ne'; exact ht.2.ne
  have only (u : I) (hu : u ∈ uIcc (L.time M s) endTime) (onPath : M.path u ∈ range L.path) :
      u = L.time M s := by
    by_contra diff
    refine L.no_contact M ex v B keep (u := u) (fun a ha eq => ?_) onPath
    exact diff (eq.symm.trans ((clear a ha).resolve_left (fun k => k (eq.symm ▸ hu))))
  have T := branch_tripod L.path_continuous M.path_continuous (L.path_injective ex)
    hi ne hit only
  have d : StartsToward M.path (L.time M s) endTime (orientRay b (M.direction L C s.swap)) := by
    cases b
    · exact dt ht.1
    · exact ft ht.2
  have read := A.exterior_cw T (fun _ => L.path_exterior _) (fun _ => M.path_exterior _)
    (fun _ => L.path_exterior _) (by simp [L.path_start,L.first.level])
    (by simp [endTime,M.path_port,(M.pick (!b)).level]) (by simp [L.path_end,L.last.level])
    ((di hi.1).on_segment hi.1.ne') (d.on_segment ne) ((fi hi.2).on_segment hi.2.ne)
  simp only [Function.comp_apply,chordTime_one,L.path_start,L.path_end,endTime,M.path_port] at read
  rw [L.event_cycle M C (s := s) h.1 b] at read
  have xy := L.ports_ne M v true (!b)
  have yz := (L.ports_ne M v false (!b)).symm
  have zx := L.ends_ne.symm
  have inj := KPortAt.point_injective B.sep ex
  rw [indicator,← A.slots B ex poles C L.first (M.pick (!b)) L.last xy yz zx,Ne,← read]
  exact ⟨A.cw_asymm,fun no =>
    (A.cw_trichotomy L.first.level (M.pick (!b)).level L.last.level (inj.ne xy)
      (inj.ne yz) (inj.ne zx)).resolve_right no⟩

theorem first_side {s : Bool × Bool} (h : L.active M fn s)
    (gap : ∀ a, L.active M fn a → L.time M a ∉ Ioo 0 (L.time M s)) :
    L.indicator M C false = L.positive M C s := by
  apply Bool.eq_iff_iff.mpr
  rw [L.end_side M ex v B poles keep h false ?_,Ne,Bool.not_eq_false]
  intro a ha
  rw [ite_eq_right Bool.false_ne_true,uIcc_of_ge unitInterval.nonneg']
  exact or_iff_not_imp_right.mpr fun ne mem =>
    gap a ha ⟨(L.event_interior M ex v B keep ha).1,mem.2.lt_of_ne ne⟩

theorem last_side {s : Bool × Bool} (h : L.active M fn s)
    (gap : ∀ a, L.active M fn a → L.time M a ∉ Ioo (L.time M s) 1) :
    (!L.positive M C s) = L.indicator M C true := by
  symm
  apply Bool.eq_iff_iff.mpr
  rw [L.end_side M ex v B poles keep h true ?_,Ne,Bool.not_eq_true,Bool.not_eq_true']
  intro a ha
  rw [ite_eq_left rfl,uIcc_of_le unitInterval.le_one']
  exact or_iff_not_imp_right.mpr fun ne mem =>
    gap a ha ⟨mem.1.lt_of_ne (Ne.symm ne),(L.event_interior M ex v B keep ha).2⟩

end KChord
end Db666.D2Geometry
