import KArc
import KIds
import KStarBatch
import D2PairTheta

/-!
# K1 and the chord-only D2 block on the concrete sphere

The K cuts and the D2 cuts use the same polygonal representative, primary
variables and width. The K1 projection keeps the original variable numbers
and omits the intervening K2 rows. Its last variable lies below the initial
cursor of the D2 block.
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

open KCompare D2ThetaRotation

/-- The rows for the K1 comparisons and their star parities, in emission order. -/
def starRows (m : Bool) := starBatch m (starID m)

theorem starRows_below (m : Bool) : ClausesBelow 49771 (starRows m) :=
  starBatch_below m (starID m) fun i k _ => starID_below m i k

theorem CrossBlocks.star_rows (C : CrossBlocks D) (ex : ExactArcs T) (poles : D.Poles)
    (bands : ∀ e, D.KAdapted e r) :
    ∃ fn : Assign, Agrees 1939 C.bandPrimary fn ∧
      (orderCNF ++ starRows (extractTheta2610PoleBits T).1).eval fn = true := by
  let m := (extractTheta2610PoleBits T).1
  let pat := P.toCrossingPattern C.frames.sign C.frames.antisymm
  obtain ⟨g,keep,defs⟩ := fill m (starID m) (starUse m) (star_fresh m) pat
  refine ⟨g,keep,(append_iff ..).mpr ⟨?_,starBatch_sat m (starID m) g defs ?_⟩⟩
  · exact (EncoderCircuit.cnf_eval_congr g (primaryAssign pat) orderCNF
      (fun k hk l hl => keep _ (orderCNF_bounded k hk l hl))).trans
        (primaryAssign_satisfies_orderCNF pat)
  · exact fun i v => (bands i).k1_sat ex poles v _ (C := C) keep (defs i)

namespace Concrete

section Sphere

variable {T : TopologicalS2Thrackle model theta2610SimpleGraph}
variable (A : PlaneFamily (parameters T)) (rot : theta2610RotOf T = .rot1)
    (poles : (A.system (exactArcs T)).TurnPoles (extractTheta2610PoleBits T).1)
include rot poles

/-- Arbitrarily close redraws support both families of cuts simultaneously. -/
theorem theta_k_bands :
    let primary := A.continuousPrimary (exactArcs T) (alternating A)
    ∀ ε : ℝ, 0 < ε → ∃ R : Redraw (parameters T), A.Represents (exactArcs T) R ε ∧
      ∃ D : PlanarDrawing R.edges, D.path = R.F ∧ D.ψ = Homeomorph.refl Sphere ∧
        D.Poles ∧ ∃ C : CrossBlocks D, C.bandPrimary = primary ∧
          ∃ ρ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ r, 0 < r → r ≤ δ →
            (∀ e, D.KAdapted e r) ∧ (∀ c, MarkedCut C c ρ r) := by
  intro primary ε pos
  obtain ⟨R,hR,D,path,chart,turn,C,eq,ρ,δ,hd,lt,marks⟩ := (theta A rot poles).2.2 ε pos
  obtain ⟨η,hη,bands⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (D.k_adapted R.exact)
  refine ⟨R,hR,D,path,chart,turn,C,eq,ρ,min δ η,lt_min hd hη,
    (min_le_left _ _).trans_lt lt,?_⟩
  exact fun r hr h => ⟨bands ⟨hr,(le_min_iff.mp h).2⟩,marks r hr (le_min_iff.mp h).1⟩

/-- No satisfying assignment to any earlier K clauses is assumed.
K2 is absent from the projected clause list. -/
theorem theta_k1_d2 (cuts : List PairFamily.ThetaCut) :
    let m := (extractTheta2610PoleBits T).1
    let primary := A.continuousPrimary (exactArcs T) (alternating A)
    let out := PairFamily.run m cuts 49771
    ∃ g : Assign, Agrees 1939 primary g ∧
      (orderCNF ++ starRows m ++ out.cnf).eval g = true := by
  intro m primary out
  obtain ⟨R,_,D,_,_,turn,C,eq,ρ,δ,pos,_,bands⟩ := theta_k_bands A rot poles 1 one_pos
  obtain ⟨K,M⟩ := bands δ pos le_rfl
  obtain ⟨L⟩ := marked_chord_table R.exact M
  obtain ⟨fn,keep,sat⟩ := C.star_rows R.exact turn K
  have below : ClausesBelow 49771 (orderCNF ++ starRows m) :=
    ClausesBelow.append (fun k hk l hl => (orderCNF_bounded k hk l hl).trans_le (by decide))
      (starRows_below m)
  obtain ⟨g,fixed,ok,_⟩ :=
    L.pairs_extend (mirror := m) rfl cuts 49771 (by decide) fn keep _ below sat
  refine ⟨g,?_,ok⟩
  rw [eq] at keep
  exact fun i hi => (fixed i (hi.trans_le (by decide : 1939 ≤ 49771))).trans (keep i hi)

/-- The unreflected archived projection. The three blocks are kept in
their original relative order with gaps in the auxiliary IDs. -/
theorem theta_archived_k1_d2 (orientation : (extractTheta2610PoleBits T).1 = false) :
    let primary := A.continuousPrimary (exactArcs T) (alternating A)
    ∃ g : Assign, Agrees 1939 primary g ∧
      (orderCNF ++ starRows false ++ archivedPairs).eval g = true := by
  obtain ⟨g,keep,sat⟩ := theta_k1_d2 A rot poles (PairFamily.archivedCuts false)
  rw [orientation] at sat
  exact ⟨g,keep,sat⟩

end Sphere
end Concrete
end Db666.D2Geometry
