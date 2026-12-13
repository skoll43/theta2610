import KChord
import KDisjoint
import KWalk

/-!
# K §4.2–4.3. The four possible crossings

A slot chooses one of the two legs at each of the two vertices.
Each common point identifies exactly one slot, and each active slot
identifies exactly one common point. In particular a shared original
edge cannot create a spurious event.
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
variable {mirror : Bool}
variable {x y z : KPortAt D e r}

namespace KChord

variable (L M : KChord D e r)

def pick (b : Bool) := if b then L.first else L.last

theorem pick_vertex (b : Bool) : (L.pick b).v = L.first.v := by
  cases b
  · exact L.same.symm
  · rfl

theorem pick_mem {p : Plane} (b : Bool) (hp : p ∈ range (L.pick b).leg.path) :
    p ∈ range L.path := by
  rw [L.path_range]
  cases b
  · exact .inr hp
  · exact .inl hp

theorem path_iff (p : Plane) :
    p ∈ range L.path ↔ ∃ b, p ∈ range (L.pick b).leg.path := by
  refine ⟨fun h => ?_,fun ⟨b,h⟩ => L.pick_mem b h⟩
  rw [L.path_range] at h
  exact h.elim (fun a => ⟨true,a⟩) (fun a => ⟨false,a⟩)

theorem four_ports (B : D.KAdapted e r) (ex : ExactArcs T) (v : L.first.v ≠ M.first.v) :
    [L.first.point,L.last.point,M.first.point,M.last.point].Nodup := by
  have inj := KPortAt.point_injective B.sep ex
  have a : L.first ≠ L.last := fun h => L.ne (congrArg KPortAt.f h)
  have b : M.first ≠ M.last := fun h => M.ne (congrArg KPortAt.f h)
  have cross (i j) : (L.pick i).point ≠ (M.pick j).point :=
    inj.ne fun eq => v ((L.pick_vertex i).symm.trans ((congrArg KPortAt.v eq).trans
      (M.pick_vertex j)))
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨⟨inj.ne a,cross true true,cross true false⟩,⟨cross false true,cross false false⟩,
    inj.ne b,not_false,List.nodup_nil⟩

private theorem pick_unique (ex : ExactArcs T) {p : Plane} {i j : Bool}
    (hp : p ∈ range (L.pick i).leg.path) (hq : p ∈ range (L.pick j).leg.path)
    (off : p ≠ D.proj (T.vertexPos L.first.v)) : i = j := by
  have apart (a : p ∈ range L.first.leg.path) (b : p ∈ range L.last.leg.path) : False := by
    obtain ⟨t,ht⟩ := a
    obtain ⟨s,hs⟩ := b
    have u := (L.fork ex).2 t s (ht.trans hs.symm)
    rw [u.1,L.first.leg.path_start] at ht
    exact off ht.symm
  cases i <;> cases j
  · rfl
  · exact (apart hq hp).elim
  · exact (apart hp hq).elim
  · rfl

noncomputable def contact (s : Bool × Bool) : Set Plane :=
  range (L.pick s.1).leg.path ∩ range (M.pick s.2).leg.path

def active (fn : Assign) (s : Bool × Bool) : Prop :=
  let x := L.pick s.1
  let y := M.pick s.2
  theta2610SimpleGraph.mustCross x.f y.f = true ∧
    (KCompare.meetsLeg e y.f x.label).eval fn = true ∧
    (KCompare.meetsLeg e x.f y.label).eval fn = true

variable (ex : ExactArcs T) (v : L.first.v ≠ M.first.v)
include ex v

theorem active_iff (B : D.KAdapted e r) (keep : Agrees 1939 C.bandPrimary fn) (s : Bool × Bool) :
    L.active M fn s ↔ (L.contact M s).Nonempty :=
  (L.pick s.1).meets_iff (M.pick s.2) B ex
    (by rw [L.pick_vertex,M.pick_vertex]; exact v) keep

theorem one_slot {p : Plane} (h : p ∈ range L.path ∩ range M.path) :
    ∃! s, p ∈ L.contact M s := by
  obtain ⟨i,hi⟩ := (L.path_iff p).mp h.1
  obtain ⟨j,hj⟩ := (M.path_iff p).mp h.2
  refine ⟨(i,j),⟨hi,hj⟩,fun s hs => Prod.ext (L.pick_unique ex hs.1 hi ?_)
    (M.pick_unique ex hs.2 hj ?_)⟩
  · rintro rfl
    exact v (((M.pick j).vertex_mem_iff ex _).mp hj |>.trans (M.pick_vertex j))
  · rintro rfl
    exact v.symm (((L.pick i).vertex_mem_iff ex _).mp hi |>.trans (L.pick_vertex i))

theorem one_point (B : D.KAdapted e r) (keep : Agrees 1939 C.bandPrimary fn)
    {s : Bool × Bool} (h : L.active M fn s) : ∃! p, p ∈ L.contact M s := by
  obtain ⟨p,hp⟩ := (L.active_iff M ex v B keep s).mp h
  have center (q : Plane) (hq : q ∈ L.contact M s) :=
    (L.pick s.1).leg_crossing_unique (M.pick s.2) ex h.1 hq.1 hq.2
  exact ⟨p,hp,fun q hq => (center q hq).trans (center p hp).symm⟩

theorem event_equiv (B : D.KAdapted e r) (keep : Agrees 1939 C.bandPrimary fn) :
    ∃ E : {s // L.active M fn s} ≃ ↥(range L.path ∩ range M.path),
      ∀ s, (E s).val ∈ L.contact M s.val := by
  let F : {s // L.active M fn s} → ↥(range L.path ∩ range M.path) := fun s =>
    let q := (L.one_point M ex v B keep s.property).exists
    ⟨q.choose,L.pick_mem _ q.choose_spec.1,M.pick_mem _ q.choose_spec.2⟩
  have hit (s) : (F s).val ∈ L.contact M s.val :=
    (L.one_point M ex v B keep s.property).exists.choose_spec
  have bij : Function.Bijective F := by
    constructor
    · intro s t eq
      apply Subtype.ext
      exact (L.one_slot M ex v (F t).property).unique (eq ▸ hit s) (hit t)
    · intro p
      obtain ⟨s,h,_⟩ := L.one_slot M ex v p.property
      have on := (L.active_iff M ex v B keep s).mpr ⟨p,h⟩
      exact ⟨⟨s,on⟩,Subtype.ext ((L.one_point M ex v B keep on).unique (hit ⟨s,on⟩) h)⟩
  exact ⟨Equiv.ofBijective F bij,hit⟩

theorem at_most_four : (range L.path ∩ range M.path).Finite ∧
    (range L.path ∩ range M.path).ncard ≤ 4 := by
  let F : ↥(range L.path ∩ range M.path) → Bool × Bool := fun p =>
    (L.one_slot M ex v p.property).exists.choose
  have mem (p) : p.val ∈ L.contact M (F p) := (L.one_slot M ex v p.property).exists.choose_spec
  have inj : Function.Injective F := by
    intro p q same
    let x := L.pick (F p).1
    let y := M.pick (F p).2
    have hp := mem p
    have hq := mem q
    rw [← same] at hq
    have xy : x.v ≠ y.v := by unfold x y; rw [L.pick_vertex,M.pick_vertex]; exact v
    cases hc : theta2610SimpleGraph.mustCross x.f y.f with
    | false => exact (Set.disjoint_left.mp (x.leg_disjoint y ex xy hc) hp.1 hp.2).elim
    | true => exact Subtype.ext ((x.leg_crossing_unique y ex hc hp.1 hp.2).trans
        (x.leg_crossing_unique y ex hc hq.1 hq.2).symm)
  rw [← Nat.card_coe_set_eq]
  exact ⟨finite_coe_iff.mp (Finite.of_injective F inj),
    (Nat.card_le_card_of_injective F inj).trans (by rw [Nat.card_eq_fintype_card]; decide)⟩

end KChord
end Db666.D2Geometry
