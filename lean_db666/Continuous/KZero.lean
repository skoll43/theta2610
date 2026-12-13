import KEvents
import KArc
import D2DisjointTripods

/-!
# K2. The empty intersection case of the signed identity

Without an active pair of legs the two arc indicators agree. The proof
uses a connector in the exterior and compares the turns of two tripods.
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

theorem path_level {p : Plane} (hp : p ∈ range L.path) :
    r ≤ tubeHeight (range (D.path e)) p := by
  obtain ⟨t,rfl⟩ := hp
  exact L.path_exterior t

theorem disjoint_sides (ex : ExactArcs T) (A : KChart D e r)
    (disj : Disjoint (range L.path) (range M.path)) :
    A.cw L.first.point M.first.point L.last.point ↔
      A.cw L.first.point M.last.point L.last.point := by
  obtain ⟨a,b,h₀,h₁,t₀,t₁,ea,eb,e₀,e₁,turn,sa,sb,s₀,s₁⟩ :=
    disjoint_tripods A.exterior_connected L.path_continuous M.path_continuous (L.path_injective ex)
      (fun _ ht => L.path_strict ht) (fun _ ht => M.path_strict ht)
      (by simp [L.path_start,L.first.level]) (by simp [L.path_end,L.last.level]) disj
  rw [L.path_start] at ea
  rw [L.path_end] at eb
  rw [M.path_start] at e₀
  rw [M.path_end] at e₁
  have ext {p : Plane} (hp : p ∈ {x : Plane | r < tubeHeight (range (D.path e)) x} ∪ range M.path) :
      r ≤ tubeHeight (range (D.path e)) p := by
    rcases hp with h | h
    · exact le_of_lt h
    · exact M.path_level h
  have common {h : I → Plane} (tr : Tripod a b h)
      (sub : range h ⊆ {x : Plane | r < tubeHeight (range (D.path e)) x} ∪ range M.path)
      (endpt : tubeHeight (range (D.path e)) (h 1) = r) :
      0 < tr.turn ↔ A.cw L.first.point (h 1) L.last.point := by
    rw [← ea,← eb]
    exact A.exterior_turn tr (fun t => L.path_level (sa (mem_range_self t)))
      (fun t => L.path_level (sb (mem_range_self t))) (fun t => ext (sub (mem_range_self t)))
      (by rw [ea,L.first.level]) (by rw [eb,L.last.level]) endpt
  rw [← e₀,← e₁,← common t₀ s₀ (by rw [e₀,M.first.level]),
    ← common t₁ s₁ (by rw [e₁,M.last.level]),turn]

theorem no_events (ex : ExactArcs T) (v : L.first.v ≠ M.first.v)
    (B : D.KAdapted e r) (keep : Agrees 1939 C.bandPrimary fn) :
    (∀ s, ¬ L.active M fn s) ↔ Disjoint (range L.path) (range M.path) := by
  constructor
  · intro off
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨s,h,_⟩ := L.one_slot M ex v ⟨hp,hq⟩
    exact off s ((L.active_iff M ex v B keep s).mpr ⟨p,h⟩)
  · intro disj s active
    obtain ⟨_,hx,hy⟩ := (L.active_iff M ex v B keep s).mp active
    exact disjoint_left.mp disj (L.pick_mem _ hx) (M.pick_mem _ hy)

theorem zero_identity (ex : ExactArcs T) (poles : D.Poles) (v : L.first.v ≠ M.first.v)
    (B : D.KAdapted e r) (keep : Agrees 1939 C.bandPrimary fn)
    (off : ∀ s, ¬ L.active M fn s) :
    let p := (L.first.code C).slot.val
    let q := (L.last.code C).slot.val
    cwStrictBetween 72 p (M.first.code C).slot.val q =
      cwStrictBetween 72 p (M.last.code C).slot.val q := by
  obtain ⟨A⟩ := B.chart
  have same := L.disjoint_sides M ex A ((L.no_events M ex v B keep).mp off)
  have four := L.four_ports M B ex v
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at four
  have start : L.first ≠ M.first := mt (congrArg KPortAt.point) four.1.2.1
  have stop : L.first ≠ M.last := mt (congrArg KPortAt.point) four.1.2.2
  have last : L.last ≠ L.first := Ne.symm (mt (congrArg KPortAt.point) four.1.1)
  have a : M.first ≠ L.last := Ne.symm (mt (congrArg KPortAt.point) four.2.1.1)
  have b : M.last ≠ L.last := Ne.symm (mt (congrArg KPortAt.point) four.2.1.2)
  exact Bool.eq_iff_iff.mpr (((A.slots B ex poles C _ _ _ start a last).symm.trans same).trans
    (A.slots B ex poles C _ _ _ stop b last))

end KChord
end Db666.D2Geometry
