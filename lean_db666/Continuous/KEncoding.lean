import KBalance
import KTheta
import KJobCounts

/-!
# K2 and the full order–K–D2 prefix

The proof follows the executable generator. It does not take an auxiliary
assignment, a traversal, or a table of signed crossings as input. The
cursor returned by all K cuts is the first free variable for D2.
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


open KCompare D2ThetaRotation

theorem CrossBlocks.k_extend (C : CrossBlocks D) (ex : ExactArcs T) (poles : D.Poles)
    (bands : ∀ e, D.KAdapted e r) (cuts : List Edge) (first : ℕ) (base : 1939 ≤ first)
    (fn : Assign) (keep : Agrees 1939 C.bandPrimary fn) :
    let out := runFamily (extractTheta2610PoleBits T).1 cuts first
    ∃ g, Agrees first fn g ∧ out.cnf.eval g = true ∧
      first ≤ out.next ∧ ClausesBelow out.next out.cnf := by
  apply runFamily_extend _ (P.toCrossingPattern C.frames.sign C.frames.antisymm)
    cuts _ _ _ base fn keep
  · intro i ids g stable defs z
    exact (bands i).k1_sat ex poles z ids (C := C) stable defs
  · intro i p hp
    obtain ⟨L,M,v,rfl⟩ := (bands i).realize_job hp
    exact L.step_extends M ex v (bands i) poles C

theorem CrossBlocks.order_k (C : CrossBlocks D) (ex : ExactArcs T) (poles : D.Poles)
    (bands : ∀ e, D.KAdapted e r) :
    let out := family (extractTheta2610PoleBits T).1
    ∃ g : Assign, Agrees 1939 C.bandPrimary g ∧ (orderCNF ++ out.cnf).eval g = true ∧
      1939 ≤ out.next ∧ ClausesBelow out.next (orderCNF ++ out.cnf) := by
  obtain ⟨g,fixed,sat,le,bound⟩ := C.k_extend ex poles bands (List.finRange 18) 1939
    le_rfl C.bandPrimary (fun _ _ => rfl)
  have ord : ClausesBelow 1939 orderCNF := orderCNF_bounded
  have orderSat : orderCNF.eval g = true :=
    (ord.congr fixed).trans (primaryAssign_satisfies_orderCNF _)
  exact ⟨g,fixed,(append_iff ..).mpr ⟨orderSat,sat⟩,le,(ord.mono le).append bound⟩

/-- A single numbering of all clauses up to the end of D2. -/
def generatedPrefix (m : Bool) (cuts : List PairFamily.ThetaCut) : CNF :=
  let k := family m
  orderCNF ++ k.cnf ++ (PairFamily.run m cuts k.next).cnf

def prefixNext (m : Bool) (cuts : List PairFamily.ThetaCut) : ℕ :=
  (PairFamily.run m cuts (family m).next).next

def archivedPrefix : CNF := generatedPrefix false (PairFamily.archivedCuts false)

namespace Concrete

section Sphere

variable {T : TopologicalS2Thrackle model theta2610SimpleGraph}
variable (A : PlaneFamily (parameters T)) (rot : theta2610RotOf T = .rot1)
    (poles : (A.system (exactArcs T)).TurnPoles (extractTheta2610PoleBits T).1)
include rot poles

theorem theta_order_k :
    let m := (extractTheta2610PoleBits T).1
    let primary := A.continuousPrimary (exactArcs T) (alternating A)
    ∃ g, Agrees 1939 primary g ∧ (orderCNF ++ familyCNF m).eval g = true ∧
      1939 ≤ (family m).next ∧ ClausesBelow (family m).next (orderCNF ++ familyCNF m) := by
  obtain ⟨R,_,D,_,_,turn,C,eq,ρ,δ,pos,_,all⟩ := theta_k_bands A rot poles 1 one_pos
  have out := C.order_k R.exact turn (all δ pos le_rfl).1
  rw [eq] at out
  exact out

theorem theta_order_k_d2 (cuts : List PairFamily.ThetaCut) :
    let m := (extractTheta2610PoleBits T).1
    let primary := A.continuousPrimary (exactArcs T) (alternating A)
    ∃ g, Agrees 1939 primary g ∧ (generatedPrefix m cuts).eval g = true ∧
      1939 ≤ prefixNext m cuts ∧ ClausesBelow (prefixNext m cuts) (generatedPrefix m cuts) := by
  intro m primary
  obtain ⟨R,_,D,_,_,turn,C,eq,ρ,δ,pos,_,all⟩ := theta_k_bands A rot poles 1 one_pos
  obtain ⟨bands,marks⟩ := all δ pos le_rfl
  obtain ⟨fn,keep,sat,base,bound⟩ := C.order_k R.exact turn bands
  obtain ⟨L⟩ := marked_chord_table R.exact marks
  obtain ⟨g,fixed,done,le,below⟩ := L.pairs_extend (mirror := m) rfl cuts
    (family m).next base fn keep _ bound sat
  rw [eq] at keep
  exact ⟨g,keep_next keep base fixed,done,base.trans le,below⟩

theorem theta_archived_prefix (orientation : (extractTheta2610PoleBits T).1 = false) :
    let primary := A.continuousPrimary (exactArcs T) (alternating A)
    ∃ g, Agrees 1939 primary g ∧ archivedPrefix.eval g = true ∧
      ClausesBelow (prefixNext false (PairFamily.archivedCuts false)) archivedPrefix := by
  obtain ⟨g,fixed,sat,_,below⟩ := theta_order_k_d2 A rot poles (PairFamily.archivedCuts false)
  rw [orientation] at sat below
  exact ⟨g,fixed,sat,below⟩

end Sphere
end Concrete
end Db666.D2Geometry
