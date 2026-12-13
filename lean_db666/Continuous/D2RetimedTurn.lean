import D2TripodGerm

/-!
# Invariance of the turn under local changes of parametrization

An initial part of each first arm runs inside its corresponding second
arm. The latter is embedded, so the shared part has continuous parameter
coordinates on both arms. Each coordinate map can be deformed to the
identity without allowing a positive time to revisit the root.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

def SharedStart (f u : I → Plane) : Prop :=
  f 0 = u 0 ∧ Function.Injective u ∧ ∀ᶠ t in 𝓝 (0 : I), f t ∈ range u

namespace Tripod

noncomputable section

private structure ArmTime where
  run : I → I
  cont : Continuous run
  zero : ∀ t, run t = 0 ↔ t = 0

namespace ArmTime

variable (r : ArmTime)

private theorem start : r.run 0 = 0 := (r.zero 0).mpr rfl

private theorem between (s t : I) :
    AffineMap.lineMap (r.run t : ℝ) (t : ℝ) (s : ℝ) ∈
      uIcc (r.run t : ℝ) (t : ℝ) := by
  rw [← segment_eq_uIcc]
  exact lineMap_mem_segment ℝ _ _ s.2

private def blend (s t : I) : I :=
  ⟨AffineMap.lineMap (r.run t : ℝ) (t : ℝ) (s : ℝ),
    uIcc_subset_Icc (r.run t).2 t.2 (r.between s t)⟩

private theorem blend_cont : Continuous (Function.uncurry r.blend) := by
  unfold Function.uncurry blend
  simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
  exact (((continuous_const.sub continuous_fst.subtype_val).mul
    (r.cont.comp continuous_snd).subtype_val).add
    (continuous_fst.subtype_val.mul continuous_snd.subtype_val)).subtype_mk _

private theorem blend_zero (s t : I) : r.blend s t = 0 ↔ t = 0 := by
  have mem : r.blend s t ∈ uIcc (r.run t) t :=
    mem_uIcc.mpr (mem_uIcc.mp (r.between s t))
  constructor
  · intro eq
    rw [eq] at mem
    rcases mem_uIcc.mp mem with h | h
    · exact (r.zero t).mp (le_antisymm h.1 unitInterval.nonneg')
    · exact le_antisymm h.1 unitInterval.nonneg'
  · rintro rfl
    simpa only [r.start, uIcc_self, mem_singleton_iff] using mem

private def atScale (s : I) : ArmTime :=
  ⟨r.blend s, r.blend_cont.uncurry_left s, r.blend_zero s⟩

private theorem first (t : I) : (r.atScale 0).run t = r.run t :=
  Subtype.ext (AffineMap.lineMap_apply_zero (k := ℝ) _ _)

private theorem last (t : I) : (r.atScale 1).run t = t :=
  Subtype.ext (AffineMap.lineMap_apply_one (k := ℝ) _ _)

end ArmTime

variable {f g h u v w : I → Plane}

private theorem fork_retime (c : Fork f g) (r s : ArmTime) :
    Fork (f ∘ r.run) (g ∘ s.run) := by
  refine ⟨by simpa only [Function.comp_apply, r.start, s.start] using c.1, ?_⟩
  intro i j eq
  obtain ⟨hi, hj⟩ := c.2 (r.run i) (s.run j) eq
  exact ⟨(r.zero i).mp hi, (s.zero j).mp hj⟩

private theorem retime (a : Tripod f g h) (r s t : ArmTime) :
    Tripod (f ∘ r.run) (g ∘ s.run) (h ∘ t.run) :=
  ⟨a.first.comp r.cont, a.second.comp s.cont, a.third.comp t.cont,
    fork_retime a.fg r s, fork_retime a.gh s t, fork_retime a.hf t r⟩

private theorem retime_turn (a : Tripod f g h) (r s t : ArmTime) :
    (a.retime r s t).turn = a.turn := by
  let family := fun z => a.retime (r.atScale z) (s.atScale z) (t.atScale z)
  have eq := turn_invariant (F := fun z => f ∘ (r.atScale z).run)
    (G := fun z => g ∘ (s.atScale z).run) (H := fun z => h ∘ (t.atScale z).run)
    (a.first.comp r.blend_cont) (a.second.comp s.blend_cont) (a.third.comp t.blend_cont)
    family
  refine (turn_congr _ (family 0) ?_ ?_ ?_).trans
    (eq.trans (turn_congr _ a ?_ ?_ ?_))
  all_goals funext x; simp only [Function.comp_apply, ArmTime.first, ArmTime.last]

/-- Find a short initial arm and its continuous parameter in the other
arm. Only the latter needs to be injective. -/
private theorem common_times (cf : Continuous f) (cu : Continuous u) (fg : Fork f g)
    (fu : SharedStart f u) :
    ∃ r s : ArmTime, f ∘ r.run = u ∘ s.run := by
  obtain ⟨root, inj, near⟩ := fu
  obtain ⟨b, hb, sub⟩ := exists_Ico_subset_of_mem_nhds near ⟨1, zero_lt_one⟩
  obtain ⟨d, pos, db⟩ := exists_between hb
  have zero (t : I) : d * t = 0 ↔ t = 0 := by
    refine ⟨fun eq => ?_, fun ht => by rw [ht, mul_zero]⟩
    by_contra ne
    have h : (0 : ℝ) < (d : ℝ) * (t : ℝ) :=
      mul_pos pos (unitInterval.pos_iff_ne_zero.mpr ne)
    exact h.ne' (congrArg Subtype.val eq)
  let r : ArmTime := ⟨(d * ·), continuous_const.mul continuous_id, zero⟩
  have inside (t : I) : f (r.run t) ∈ range u :=
    sub ⟨unitInterval.nonneg', unitInterval.mul_le_left.trans_lt db⟩
  choose q hq using inside
  have eq : u ∘ q = f ∘ r.run := funext hq
  have cq : Continuous q := (cu.isClosedEmbedding inj).isEmbedding.continuous_iff.mpr
    (eq.symm ▸ cf.comp r.cont)
  refine ⟨r, ⟨q, cq, ?_⟩, eq.symm⟩
  intro t
  constructor
  · intro ht
    have contact : f (r.run t) = g 0 :=
      (hq t).symm.trans ((congrArg u ht).trans (root.symm.trans fg.1))
    exact (r.zero t).mp (fg.2 _ _ contact).1
  · rintro rfl
    exact inj ((hq 0).trans ((congrArg f r.start).trans root))

/-- The turn depends only on the initial images of the three arms. The
inclusion of images in `SharedStart` is one-sided. -/
theorem same_initial (a : Tripod f g h) (b : Tripod u v w)
    (fu : SharedStart f u) (gv : SharedStart g v) (hw : SharedStart h w) :
    a.turn = b.turn := by
  obtain ⟨r, r', er⟩ := common_times a.first b.first a.fg fu
  obtain ⟨s, s', es⟩ := common_times a.second b.second a.gh gv
  obtain ⟨t, t', et⟩ := common_times a.third b.third a.hf hw
  rw [← a.retime_turn r s t, ← b.retime_turn r' s' t']
  exact turn_congr _ _ er es et

end

end Tripod

end Db666.D2Geometry
