import SphereForced
import KEncoding

/-!
# The whole prefix from a plane chart with alternating crossings

The construction of the marked cuts uses the geometric rotations at
the two poles. The unrelated conclusion about the stored permutation
in theta_marked_bands is not required for the prefix.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane D2Incidence ContinuousCrossingOrder Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {r : ℝ}

open KCompare D2ThetaRotation

theorem CrossBlocks.common_cuts (C : CrossBlocks D) (ex : ExactArcs T)
    (poles : D.Poles) :
    ∃ ρ r : ℝ, 0 < r ∧ r < ρ ∧ (∀ e, D.KAdapted e r) ∧ (∀ c, MarkedCut C c ρ r) := by
  let _ := finite_cuts theta2610SimpleGraph
  obtain ⟨ρ,_,_,δ,hd,lt,loc⟩ :=
    D.adapted_windows ex (fun _ _ => univ) (fun _ _ _ => univ_mem)
  have all := eventually_all.mpr fun c =>
    (D.band_poles ex c poles).and ((D.band_chart ex c).and (C.band_banks ex c))
  have small_r : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc (0 : ℝ) δ := Ioc_mem_nhdsGT hd
  obtain ⟨r,small,k,holds⟩ := (small_r.and ((D.k_adapted ex).and all)).exists
  refine ⟨ρ,r,small.1,small.2.trans_lt lt,k,fun c => ?_⟩
  obtain ⟨stars,⟨A⟩,banks⟩ := holds c
  have l := loc r small.1 small.2 c
  exact ⟨l,stars,banks,banks.coverage ex stars,A,A.encoded l.direct ex stars C⟩

/-- The geometric assignment and the running upper bound on identifiers. -/
def PrefixModel (a : Assign) : Prop :=
  ∃ g : Assign, Agrees 1939 a g ∧ archivedPrefix.eval g = true ∧
    ClausesBelow (prefixNext false (PairFamily.archivedCuts false)) archivedPrefix

/-- One pole turn controls both lists. The bit is only used to choose the
indexing of the previously constructed K and D2 tables. -/
theorem PlaneFamily.oriented_prefix (A : PlaneFamily P) (ex : ExactArcs T)
    (alt : A.Alternating ex) (ori : (extractTheta2610PoleBits T).1 = false)
    (first : (A.system ex).PoleTurn false 0 0 2 8) :
    (A.system ex).TurnPoles false ∧ PrefixModel (A.continuousPrimary ex alt) := by
  obtain ⟨R,rep,E,paths,_,⟨C⟩⟩ := A.regularize ex alt zero_lt_one
  have pole := A.first_of_turn ex rep paths (by rw [ori]; exact first)
  obtain ⟨δ,hδ,all⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (E.k_adapted R.exact)
  have both := PoleParity.forced R.exact (all ⟨hδ,le_rfl⟩ (0 : Edge)) pole C ori
  refine ⟨ori ▸ A.turns_of_poles ex rep paths both,?_⟩
  obtain ⟨ρ,r,_,_,bands,marks⟩ := C.common_cuts R.exact both
  obtain ⟨fn,keep,sat,base,bound⟩ := C.order_k R.exact both bands
  have eq : (extractTheta2610PoleBits R.thrackle).1 = false := ori
  let m := (extractTheta2610PoleBits R.thrackle).1
  obtain ⟨L⟩ := marked_chord_table R.exact marks
  obtain ⟨g,fixed,done,_,below⟩ := L.pairs_extend (mirror := m) rfl
    (PairFamily.archivedCuts false) (family m).next base fn keep _ bound sat
  change (generatedPrefix m (PairFamily.archivedCuts false)).eval g = true at done
  change ClausesBelow (prefixNext m (PairFamily.archivedCuts false))
    (generatedPrefix m (PairFamily.archivedCuts false)) at below
  have meq : m = false := eq
  rw [meq] at done below
  rw [A.continuousPrimary_eq ex alt rep paths C]
  exact ⟨g,keep_next keep base fixed,done,below⟩

end Db666.D2Geometry
