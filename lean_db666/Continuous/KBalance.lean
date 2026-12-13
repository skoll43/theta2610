import KIdentity
import KRun
import KArcStep
import KJobs

/-!
# K2. Solving one pair on the shared comparison cache

The two arc lookups and the activation gates use the same four labels.
The geometric traversal supplies the integer equation of the grouped
sum. Its new variables do not change either of the arc readings.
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

open KCompare KIntersection

variable (ex : ExactArcs T) (v : L.first.v ≠ M.first.v)
    (B : D.KAdapted e r) (poles : D.Poles)
include ex v B poles

theorem body_extend (keep : Agrees 1939 C.bandPrimary fn)
    (first : ℕ) (base : 1939 ≤ first) (a b : Bit) (ha : a.below first) (hb : b.below first)
    (left : a.eval fn = L.indicator M C false) (right : b.eval fn = L.indicator M C true) :
    ∃ g : Assign, Agrees first fn g ∧ ((L.input M).body first a b).eval g = true := by
  let p := L.input M
  let ids := p.andId first
  obtain ⟨order,walk,_⟩ := L.traversal M ex v B poles keep ids
  obtain ⟨valid,fresh,gates,terms⟩ := p.bounds (L.input_valid M) base
  have gEq := L.pair_gates M C first
  have tEq := L.pair_terms M C first
  have count := k2_extension walk fn first (p.sumStart first)
    (L.pair_readings_of_le M C ids keep base) a b ha hb left right []
    (by simp) rfl
  dsimp only [ids,p] at count
  rw [gEq,tEq] at count
  obtain ⟨g,agrees,sat⟩ := count valid fresh gates terms
  rw [List.nil_append] at sat
  exact ⟨g,agrees,sat⟩

theorem step_extends (C : CrossBlocks D) :
    StepExtends (extractTheta2610PoleBits T).1 e
      (P.toCrossingPattern C.frames.sign C.frames.antisymm) (L.input M) := by
  intro st fn cache
  let m := (extractTheta2610PoleBits T).1
  let p := L.input M
  let a := st.arc m e M.first.label L.first.label L.last.label
  let b := a.state.arc m e M.last.label L.first.label L.last.label
  have pq := KPortAt.label_injective.ne L.ends_ne
  obtain ⟨f,fixA,sa,satA,growA,belowA,litA,readA⟩ :=
    cache.arc M.first.valid L.first.valid L.last.valid pq
      (KPortAt.label_injective.ne (L.ports_ne M v false true))
      (KPortAt.label_injective.ne (L.ports_ne M v true true).symm)
  obtain ⟨h,fixB,sb,satB,growB,belowB,litB,readB⟩ :=
    sa.arc M.last.valid L.first.valid L.last.valid pq
      (KPortAt.label_injective.ne (L.ports_ne M v false false))
      (KPortAt.label_injective.ne (L.ports_ne M v true false).symm)
  have ha : (asBit a.out).below b.state.next := (litA.mono growB).bit
  have hb : (asBit b.out).below b.state.next := litB.bit
  have left : (asBit a.out).eval h = L.indicator M C false :=
    (asBit_eval _ _).trans ((litA.congr fixB).trans readA)
  have right : (asBit b.out).eval h = L.indicator M C true :=
    (asBit_eval _ _).trans readB
  obtain ⟨g,fixed,sat⟩ := L.body_extend M ex v B poles (C := C) sb.keep
    b.state.next sb.base _ _ ha hb left right
  obtain ⟨grow,bound⟩ := p.body_below (L.input_valid M) sb.base ha hb
  have earlier : (a.cnf ++ b.cnf).eval h = true :=
    (append_iff ..).mpr ⟨(belowA.congr fixB).trans satA,satB⟩
  have below : ClausesBelow b.state.next (a.cnf ++ b.cnf) :=
    (belowA.mono growB).append belowB
  exact ⟨g,keep_next (keep_next fixA growA fixB) (growA.trans growB) fixed,
    sb.lift grow fixed,(append_iff ..).mpr ⟨(below.congr fixed).trans earlier,sat⟩,
    (growA.trans growB).trans grow,(below.mono grow).append bound⟩

end KChord
end Db666.D2Geometry
