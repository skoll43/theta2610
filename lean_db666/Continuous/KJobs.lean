import KPairMatch
import KReading

/-!
# K2. Realization of every enumerated pair

The generator visits exterior vertices in increasing order, and at each
vertex visits increasing pairs of edge numbers. The local realization
theorem supplies the unique port of each eligible incidence.
-/

namespace Db666.KCompare

open Theta2610Encoder D2ThetaRotation D2Incidence

theorem mem_incidentPairs_iff {z : Fin 17} {a : Label × Label} :
    a ∈ incidentPairs z ↔
      ∃ e f : Edge, Incident theta2610SimpleGraph e z ∧ Incident theta2610SimpleGraph f z ∧
        e < f ∧ a = ((e, z), (f, z)) := by
  simp only [incidentPairs, List.mem_flatMap, List.mem_filterMap, mem_incident_iff]
  constructor
  · rintro ⟨e, he, f, hf, h⟩
    split at h
    · exact ⟨e, f, he, hf, by assumption, (Option.some.inj h).symm⟩
    · contradiction
  · rintro ⟨e, f, he, hf, lt, rfl⟩
    exact ⟨e, he, f, hf, ite_eq_left lt⟩

theorem mem_jobs_iff {r : Edge} {p : PairInput} :
    p ∈ jobs r ↔
      ∃ z w : Fin 17, KStar.offCut theta2610SimpleGraph r z = true ∧
        KStar.offCut theta2610SimpleGraph r w = true ∧ z < w ∧
        ∃ a ∈ incidentPairs z, ∃ b ∈ incidentPairs w, p = ⟨r, a.1, a.2, b.1, b.2⟩ := by
  constructor
  · intro mem
    obtain ⟨z, hz, row⟩ := List.mem_flatMap.mp mem
    obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp row
    split at h
    · obtain ⟨a, ha, h'⟩ := List.mem_flatMap.mp h
      obtain ⟨b, hb, eq⟩ := List.mem_map.mp h'
      exact ⟨z, w, (List.mem_filter.mp hz).2, (List.mem_filter.mp hw).2, by assumption,
        a, ha, b, hb, eq.symm⟩
    · contradiction
  · rintro ⟨z, w, hz, hw, lt, a, ha, b, hb, rfl⟩
    refine List.mem_flatMap.mpr ⟨z, List.mem_filter.mpr ⟨List.mem_finRange _, hz⟩,
      List.mem_flatMap.mpr ⟨w, List.mem_filter.mpr ⟨List.mem_finRange _, hw⟩, ?_⟩⟩
    rw [ite_eq_left lt]
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

theorem job_cut {r : Edge} {p : PairInput} (mem : p ∈ jobs r) : p.r = r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := mem_jobs_iff.mp mem
  rfl

end Db666.KCompare

namespace Db666.D2Geometry.PlanarDrawing.KAdapted

open ContinuousCrossingOrder Theta2610Encoder KCompare

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {r : Edge} {w : ℝ}
variable (B : D.KAdapted r w)
include B

theorem realize_incident_pair {z : Fin 17} (off : KStar.offCut theta2610SimpleGraph r z = true)
    {a : Label × Label} (mem : a ∈ incidentPairs z) :
    ∃ L : KChord D r w, L.first.v = z ∧ L.first.label = a.1 ∧ L.last.label = a.2 := by
  obtain ⟨e, f, he, hf, lt, rfl⟩ := mem_incidentPairs_iff.mp mem
  have outside : ¬ D2Incidence.Incident theta2610SimpleGraph r z := by
    simp only [KStar.offCut, Bool.and_eq_true] at off
    exact fun hit => hit.elim (bne_iff_ne.mp off.1) (bne_iff_ne.mp off.2)
  obtain ⟨x, hx, _⟩ := B.realize_label (p := (e, z)) ⟨he, outside⟩
  obtain ⟨y, hy, _⟩ := B.realize_label (p := (f, z)) ⟨hf, outside⟩
  have hxv : x.v = z := congrArg Prod.snd hx
  have hyv : y.v = z := congrArg Prod.snd hy
  have ne : x.f ≠ y.f := fun eq => lt.ne
    ((congrArg Prod.fst hx).symm.trans (eq.trans (congrArg Prod.fst hy)))
  exact ⟨⟨x, y, hxv.trans hyv.symm, ne⟩, hxv, hx, hy⟩

theorem realize_job {p : PairInput} (mem : p ∈ jobs r) :
    ∃ L M : KChord D r w, L.first.v ≠ M.first.v ∧ L.input M = p := by
  obtain ⟨z, u, hz, hu, lt, a, ha, b, hb, rfl⟩ := mem_jobs_iff.mp mem
  obtain ⟨L, lv, la, lb⟩ := B.realize_incident_pair hz ha
  obtain ⟨M, mv, ma, mb⟩ := B.realize_incident_pair hu hb
  exact ⟨L, M, by rw [lv, mv]; exact lt.ne, by rw [KChord.input, la, lb, ma, mb]⟩

end Db666.D2Geometry.PlanarDrawing.KAdapted
