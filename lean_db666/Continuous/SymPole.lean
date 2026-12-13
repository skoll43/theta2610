import R3Sphere
import D2RetimedTurn

/-!
# Exchanging the poles and reflecting the chart

A half-gap at the end of an old edge and a half-gap at the start
of its reversal share their initial images. This comparison uses no
identification of the two crossing meshes.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.ThetaSym

open D2Geometry SphereReduction Theta2610Encoder

theorem terminal_reverse (F G : ArcSystem Edge) (v w : Fin 17) (e d : Edge)
    (old : terminalTime theta2610SimpleGraph v e = 1)
    (new : terminalTime theta2610SimpleGraph w d = 0)
    (rev : ∀ s, G.f d s = F.f e (unitInterval.symm s)) :
    SharedStart ((F.terminalArm v e).path F.f) ((G.terminalArm w d).path G.f) := by
  let i := F.terminalArm v e
  let j := G.terminalArm w d
  have one : i.time 0 = 1 := i.time_zero.trans ((F.terminalArm_start v e).trans old)
  have zero : j.time 0 = 0 := j.time_zero.trans ((G.terminalArm_start w d).trans new)
  have pos : 0 < j.time 1 :=
    unitInterval.pos_iff_ne_zero.mpr fun h => one_ne_zero (j.time_injective (h.trans zero.symm))
  have near : Tendsto (unitInterval.symm ∘ i.time) (𝓝 0) (𝓝 0) := by
    have ct := (unitInterval.continuous_symm.comp i.time_continuous).tendsto 0
    rwa [Function.comp_apply, one, unitInterval.symm_one] at ct
  change SharedStart (i.path F.f) (j.path G.f)
  have ie : i.gap.e = e := F.terminalArm_edge v e
  have jd : j.gap.e = d := G.terminalArm_edge w d
  refine ⟨?_, (G.inj _).comp j.time_injective, ?_⟩
  · rw [ArcSystem.Arm.path, ArcSystem.Arm.path, ie, jd, rev, zero, one, unitInterval.symm_zero]
  filter_upwards [near.eventually_lt_const pos] with t ht
  have mem : unitInterval.symm (i.time t) ∈ uIcc (j.time 0) (j.time 1) := by
    rw [zero]
    exact mem_uIcc.mpr (.inl ⟨unitInterval.nonneg', ht.le⟩)
  obtain ⟨s,_,eq⟩ := intermediate_value_uIcc j.time_continuous.continuousOn mem
  exact ⟨s,by rw [ArcSystem.Arm.path, ArcSystem.Arm.path, ie, jd, rev, eq,
    unitInterval.symm_involutive]⟩

/-- At the second pole the positive triple is (1,7,17). Reversal
transports it to (0,2,8), so reflection gives the prescribed first-pole
order (0,8,2). -/
theorem pole_reverse {U V : Drawing} {A : R3.Chart U} {B : R3.Chart V}
    (h0 : ∀ s, B.path (0 : Edge) s = A.path (1 : Edge) (unitInterval.symm s))
    (h2 : ∀ s, B.path (2 : Edge) s = A.path (7 : Edge) (unitInterval.symm s))
    (h8 : ∀ s, B.path (8 : Edge) s = A.path (17 : Edge) (unitInterval.symm s))
    (pole : (A.system (Concrete.exactArcs U)).PoleTurn false 1 1 17 7) :
    R3.Oriented B.reflect := by
  let F := A.system (Concrete.exactArcs U)
  let G := B.system (Concrete.exactArcs V)
  have x := terminal_reverse F G 1 0 1 0 rfl rfl h0
  have y := terminal_reverse F G 1 0 7 2 rfl rfl h2
  have z := terminal_reverse F G 1 0 17 8 rfl rfl h8
  obtain ⟨a,pos⟩ := pole
  have b := G.terminal_tripod 0 0 2 8 (by decide) (by decide) (by decide)
    (by rw [← G.terminalArm_root, ← G.terminalArm_root]
        exact x.1.symm.trans (a.fg.1.trans y.1))
    (by rw [← G.terminalArm_root, ← G.terminalArm_root]
        exact y.1.symm.trans (a.gh.1.trans z.1))
  have turn : G.PoleTurn true 0 0 2 8 := ⟨b, pos.trans_eq (a.same_initial b x y z)⟩
  exact B.reflect_poleTurn (Concrete.exactArcs V) turn

end Db666.ThetaSym
