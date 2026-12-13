import KTripod
import KAdapted

/-!
# K2 §4.1. A proper chord through an exterior vertex

The first leg runs backwards from its port to the common vertex. The
second runs forwards to the last port. The two embedded legs meet only
at the vertex, and the level of the tube is strictly greater than its
radius everywhere except at the two ports.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S G} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Fin G.numEdges} {r : ℝ}

structure KChord (D : PlanarDrawing P) (e : Fin G.numEdges) (r : ℝ) where
  first : KPortAt D e r
  last : KPortAt D e r
  same : first.v = last.v
  ne : first.f ≠ last.f

namespace KChord

variable (L : KChord D e r)

theorem fork (ex : ExactArcs T) : Fork L.first.leg.path L.last.leg.path := by
  obtain ⟨⟨f,v,z,_,_,a⟩, ⟨g,w,t,_,_,b⟩, same, ne⟩ := L
  change v = w at same
  subst w
  exact a.fork b ex ne

private noncomputable def left : Path (D.proj (T.vertexPos L.first.v)) L.first.point :=
  ⟨⟨L.first.leg.path, L.first.leg.path_continuous⟩, L.first.leg.path_start, L.first.leg.path_end⟩

private noncomputable def right : Path (D.proj (T.vertexPos L.first.v)) L.last.point :=
  ⟨⟨L.last.leg.path, L.last.leg.path_continuous⟩, by rw [L.same]; exact L.last.leg.path_start,
    L.last.leg.path_end⟩

noncomputable def path : I → Plane := L.left.symm.trans L.right

theorem path_start : L.path 0 = L.first.point := (L.left.symm.trans L.right).source

theorem path_end : L.path 1 = L.last.point := (L.left.symm.trans L.right).target

theorem path_continuous : Continuous L.path := (L.left.symm.trans L.right).continuous

theorem path_range : range L.path = range L.first.leg.path ∪ range L.last.leg.path := by
  rw [path, Path.trans_range, Path.symm_range]
  rfl

theorem path_injective (ex : ExactArcs T) : Function.Injective L.path := by
  have inj : Function.Injective L.left.symm :=
    L.first.leg.path_injective.comp unitInterval.symm_involutive.injective
  have inj' : Function.Injective L.right := L.last.leg.path_injective
  have meet {s t : I} (eq : L.left.symm s = L.right t) : (t : ℝ) = 0 := by
    have ht := ((L.fork ex).2 (unitInterval.symm s) t eq).2
    simp [ht]
  intro s t eq
  rw [path, Path.trans_apply, Path.trans_apply] at eq
  apply Subtype.ext
  split_ifs at eq
  · have h := congrArg Subtype.val (inj eq)
    dsimp at h
    linarith
  · have h := meet eq
    dsimp at h
    linarith
  · have h := meet eq.symm
    dsimp at h
    linarith
  · have h := congrArg Subtype.val (inj' eq)
    dsimp at h
    linarith

theorem path_exterior (t : I) : r ≤ tubeHeight (range (D.path e)) (L.path t) := by
  have mem : L.path t ∈ range L.path := mem_range_self _
  rw [L.path_range] at mem
  rcases mem with ⟨s, eq⟩ | ⟨s, eq⟩
  · rw [← eq]
    exact L.first.leg.path_exterior _
  · rw [← eq]
    exact L.last.leg.path_exterior _

theorem path_strict {t : I} (ht : t ∈ Ioo 0 1) :
    r < tubeHeight (range (D.path e)) (L.path t) := by
  have lo : (0 : ℝ) < t := ht.1
  have hi : (t : ℝ) < 1 := ht.2
  rw [path, Path.trans_apply]
  split
  · rw [Path.symm_apply, Function.comp_apply]
    apply L.first.leg.path_strict
    intro eq
    have val := congrArg Subtype.val eq
    dsimp [unitInterval.symm] at val
    linarith
  · apply L.last.leg.path_strict
    intro eq
    have val := congrArg Subtype.val eq
    dsimp at val
    linarith

/-- The chord on the original sphere, in the exterior disk supplied by adaptation. -/
noncomputable def run : I → S.Point := D.ψ.symm ∘ OnePoint.some ∘ L.path

theorem run_continuous : Continuous L.run :=
  D.ψ.symm.continuous.comp (OnePoint.continuous_coe.comp L.path_continuous)

theorem run_injective (ex : ExactArcs T) : Function.Injective L.run :=
  D.ψ.symm.injective.comp (OnePoint.coe_injective.comp (L.path_injective ex))

theorem project_run (t : I) : D.ψ (L.run t) = (L.path t : Sphere) :=
  D.ψ.apply_symm_apply _

theorem proper (ex : ExactArcs T) (B : D.KAdapted e r) :
    ProperChord L.run {p | r ≤ tubeHeight (range (D.path e)) (D.ψ p)} 0 1 := by
  let _ := D.ψ.symm.t2Space
  have gap : Gap ((tubeHeight (range (D.path e)) ∘ D.ψ) ∘ L.run) r 0 1 := by
    refine ⟨zero_lt_one, ?_, ?_, fun t ht => ?_⟩
    · simp only [Function.comp_apply, L.project_run, L.path_start, L.first.level]
    · simp only [Function.comp_apply, L.project_run, L.path_end, L.last.level]
    · simpa only [Function.comp_apply, L.project_run] using L.path_strict ht
  exact gap.proper L.run_continuous (L.run_injective ex)
    ((tubeHeight_continuous (isCompact_range (D.path_continuous e))
      (range_nonempty _)).comp D.ψ.continuous) B.disks

theorem proper_sphere (ex : ExactArcs T) (B : D.KAdapted e r) :
    ProperChord (OnePoint.some ∘ L.path)
      {p : Sphere | r ≤ tubeHeight (range (D.path e)) p} 0 1 := by
  let h := tubeHeight (range (D.path e))
  have hc : Continuous h :=
    tubeHeight_continuous (isCompact_range (D.path_continuous e)) (range_nonempty _)
  have edge : frontier {p | r ≤ h p} = {p | h p = r} := by
    apply (Set.preimage_injective.mpr D.ψ.surjective)
    rw [D.ψ.preimage_frontier]
    exact B.disks.frontier_out
  apply proper_chord (OnePoint.continuous_coe.comp L.path_continuous)
    (OnePoint.coe_injective.comp (L.path_injective ex)) (isClosed_le continuous_const hc)
    zero_lt_one
  · rw [edge, Function.comp_apply, L.path_start]
    exact L.first.level
  · rw [edge, Function.comp_apply, L.path_end]
    exact L.last.level
  · have high : {p | r < h p} ⊆ interior {p | r ≤ h p} :=
      interior_maximal (fun _ hp => (show r < h _ from hp).le) (isOpen_lt continuous_const hc)
    exact fun _ ht => high (L.path_strict ht)

end KChord
end Db666.D2Geometry
