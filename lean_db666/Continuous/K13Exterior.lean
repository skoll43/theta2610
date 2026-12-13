import D2PairSides
import KBranches

/-!
# Sides of a chord in the exterior of a metric band

Join a point avoiding the chord to the boundary, and read the side
there. The first boundary contact exists because a simple polygonal arc
admits arbitrarily thin closed disk neighbourhoods. The answer does not
depend on the access path.
-/

open Set Filter Topology Metric
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane D2Incidence ContinuousCrossingOrder Theta2610Encoder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {q : ChordInput} {x y z : Plane}

namespace MiddleChord

variable (M : MiddleChord D r q)

def free : Set Plane :=
  {p | r ≤ tubeHeight (range (D.spine q.c)) p ∧ p ∉ range M.path}

def side (A : BandChart D q.c r) (z : Plane) : Prop :=
  ∃ p : Plane, JoinedIn M.free z p ∧ tubeHeight (range (D.spine q.c)) p = r ∧
    A.cw M.left.point p M.right.point

theorem side_joined (A : BandChart D q.c r) (link : JoinedIn M.free x y) :
    M.side A x ↔ M.side A y := by
  constructor
  · rintro ⟨p, access, level, cw⟩
    exact ⟨p, link.symm.trans access, level, cw⟩
  · rintro ⟨p, access, level, cw⟩
    exact ⟨p, link.trans access, level, cw⟩

theorem side_path (A : BandChart D q.c r) {N : I → Plane} (ct : Continuous N)
    (ext : ∀ t, r ≤ tubeHeight (range (D.spine q.c)) (N t))
    (off : ∀ t, N t ∉ range M.path) :
    M.side A (N 0) ↔ M.side A (N 1) :=
  M.side_joined A ⟨⟨⟨N, ct⟩, rfl, rfl⟩, fun t => ⟨ext t, off t⟩⟩

end MiddleChord

namespace Polyline

variable {f : I → Plane}

private theorem block_preimage {a b : I} (ne : a ≠ b) (d : I × I) :
    ∃ w : I × I, chordTime a b ⁻¹' Icc d.1 d.2 = Icc w.1 w.2 := by
  let s := chordTime a b ⁻¹' Icc d.1 d.2
  have compact : IsCompact s := (isClosed_Icc.preimage (chordTime_continuous a b)).isCompact
  rcases eq_empty_or_nonempty s with empty | has
  · exact ⟨(1,0), empty.trans (Icc_eq_empty_of_lt zero_lt_one).symm⟩
  obtain ⟨i, hi⟩ := compact.exists_isLeast has
  obtain ⟨j, hj⟩ := compact.exists_isGreatest has
  refine ⟨(i,j), Subset.antisymm (fun _ h => ⟨hi.2 h, hj.2 h⟩) ?_⟩
  intro t ht
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact ordConnected_Icc.out hi.1 hj.1
      (((chordTime_mono a b).mpr lt).monotone.mapsTo_Icc ht)
  · exact ordConnected_Icc.out hj.1 hi.1
      (((chordTime_anti a b).mpr lt).antitone.mapsTo_Icc ht)

/-- Clipping a finite polygonal path works in either time orientation. -/
noncomputable def clipped (F : Polyline f) {a b : I} (ne : a ≠ b) :
    Polyline (f ∘ chordTime a b) := by
  let cut := fun d => (block_preimage ne d).choose
  have eq (d) : chordTime a b ⁻¹' Icc d.1 d.2 = Icc (cut d).1 (cut d).2 :=
    (block_preimage ne d).choose_spec
  refine ⟨F.blocks.image cut, ?_, ?_⟩
  · intro t
    obtain ⟨d, mem, hit⟩ := F.cover (chordTime a b t)
    exact ⟨cut d, Finset.mem_image_of_mem _ mem, (eq d) ▸ (show t ∈ chordTime a b ⁻¹'
      Icc d.1 d.2 from hit)⟩
  · intro w hw
    obtain ⟨d, mem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨p, v, line⟩ := F.linear d mem
    refine ⟨(p.1 + a * v.1, p.2 + a * v.2), (((b : ℝ) - a) * v.1, ((b : ℝ) - a) * v.2),
      fun t ht => ?_⟩
    rw [← eq d] at ht
    rw [Function.comp_apply, line _ ht]
    apply Prod.ext <;> simp only [chordTime, AffineMap.lineMap_apply_module, smul_eq_mul] <;> ring

/-- Two specified points survive outside the same sufficiently thin
tube. Its open exterior supplies a path missing the whole centreline. -/
theorem joined_compl (F : Polyline f) (ct : Continuous f) (inj : Function.Injective f)
    (hx : x ∉ range f) (hy : y ∉ range f) : JoinedIn (range f)ᶜ x y := by
  have disj : Disjoint (range f) ({x,y} : Set Plane) := by simp [hx, hy]
  have far := thick_disjoint (isCompact_range ct)
    (show IsCompact ({x,y} : Set Plane) from isCompact_singleton.insert _) disj
  obtain ⟨δ, ⟨H, img, _⟩, sep, pos⟩ := ((F.tube_homeomorph_isotopy ct inj).and
    (far.and (eventually_mem_nhdsWithin))).exists
  change 0 < δ at pos
  have contain {K : Set Plane} : K ⊆ thick K δ :=
    fun p hp => ⟨p, hp, mem_closedBall_self pos.le⟩
  have outside : IsPathConnected (thick (range f) δ)ᶜ := by
    rw [← img, ← H.image_compl]
    have eq : (closedBall (0 : Plane) δ)ᶜ = {z : Plane | δ < ‖z‖} := by
      ext z
      simp [mem_closedBall]
    rw [eq]
    exact (square_exterior_connected δ).image H.continuous
  have free : ({x,y} : Set Plane) ⊆ (thick (range f) δ)ᶜ :=
    fun _ hp m => disjoint_left.mp sep m (contain hp)
  exact (outside.joinedIn _ (free (by simp : x ∈ ({x,y} : Set Plane)))
    _ (free (by simp : y ∈ ({x,y} : Set Plane)))).mono (compl_subset_compl.mpr contain)

end Polyline

namespace BandChart

variable (A : BandChart D c r)
include A

private theorem outside_iff (p : Plane) :
    r < ‖A.H.symm p‖ ↔ r < tubeHeight (range (D.spine c)) p :=
  not_le.symm.trans ((not_congr (A.inBand p)).trans not_le)

private theorem leave_boundary (p : Plane) (level : tubeHeight (range (D.spine c)) p = r) :
    ∃ b : I → Plane, Continuous b ∧ b 0 = p ∧
      ∀ t, 0 < t → r < tubeHeight (range (D.spine c)) (b t) := by
  let b : I → Plane := fun t => A.H ((1 + (t : ℝ)) • A.H.symm p)
  refine ⟨b, by unfold b; fun_prop, by simp [b], fun t pos => ?_⟩
  rw [← A.outside_iff, show b t = _ from rfl, A.H.symm_apply_apply, norm_smul,
    (A.boundary p).mpr level, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg zero_le_one t.2.1)]
  exact lt_mul_of_one_lt_left A.pos (lt_add_of_pos_right _ (show (0 : ℝ) < t from pos))

/-- Removing any subset of the boundary leaves the closed exterior
path connected. This allows a comparison path to follow the boundary. -/
theorem exterior_between {U : Set Plane}
    (inside : {p : Plane | r < tubeHeight (range (D.spine c)) p} ⊆ U)
    (outside : U ⊆ {p : Plane | r ≤ tubeHeight (range (D.spine c)) p}) :
    IsPathConnected U := by
  obtain ⟨p, hp⟩ := A.exterior_connected.nonempty
  refine ⟨p, inside hp, fun y hy => ?_⟩
  have direct (z : Plane) (hz : r < tubeHeight (range (D.spine c)) z) :=
    (A.exterior_connected.joinedIn p hp z hz).mono inside
  rcases (show r ≤ tubeHeight (range (D.spine c)) y from outside hy).eq_or_lt with eq | lt
  · obtain ⟨b, cb, start, high⟩ := A.leave_boundary y eq.symm
    refine (direct _ (high 1 zero_lt_one)).trans (JoinedIn.symm ?_)
    refine ⟨⟨⟨b, cb⟩, start, rfl⟩, fun t => ?_⟩
    change b t ∈ U
    rcases (show 0 ≤ t from unitInterval.nonneg').eq_or_lt with h | h
    · rwa [← h, start]
    · exact inside (high t h)
  · exact direct _ lt

end BandChart

section ContinueArm

variable {f g h : I → Plane}

private theorem reverse_fork (a : Fork f g) : Fork g f :=
  ⟨a.1.symm, fun i j eq => (a.2 j i eq.symm).symm⟩

private theorem append_fork {a : Path x y} (b : Path y z)
    (sep : Fork f a) (off : ∀ t, b t ∉ range f) : Fork f (a.trans b) := by
  refine ⟨sep.1.trans (a.source.trans (a.trans b).source.symm), fun i j eq => ?_⟩
  rw [Path.trans_apply] at eq
  split at eq
  · obtain ⟨left, right⟩ := sep.2 _ _ eq
    have ht := congrArg Subtype.val right
    change 2 * (j : ℝ) = 0 at ht
    exact ⟨left, Subtype.ext ((mul_eq_zero.mp ht).resolve_left two_ne_zero)⟩
  · exact (off _ ⟨i, eq⟩).elim

private theorem shorter_fork (a : Fork f g) {u : I} (pos : 0 < u) :
    Fork f (fun t => g (u * t)) := by
  refine ⟨by simpa using a.1, fun i j eq => ?_⟩
  obtain ⟨left, right⟩ := a.2 i (u * j) eq
  exact ⟨left, Subtype.ext ((mul_eq_zero.mp (show (u : ℝ) * j = 0 from
    congrArg Subtype.val right)).resolve_left (show (u : ℝ) ≠ 0 from ne_of_gt pos))⟩

/-- Varying only the length of the third branch keeps the full turn,
even if this branch intersects itself. -/
theorem Tripod.append_third {a : Path x y} (t : Tripod f g a) (b : Path y z)
    (off₁ : ∀ u, b u ∉ range f) (off₂ : ∀ u, b u ∉ range g) :
    ∃ t' : Tripod f g (a.trans b), t'.turn = t.turn := by
  let k := a.trans b
  have first := append_fork b (reverse_fork t.hf) off₁
  have second := append_fork b t.gh off₂
  have full : Tripod f g k :=
    ⟨t.first, t.second, k.continuous, t.fg, second, reverse_fork first⟩
  let G := fun s u : I => k (max hubTime s * u)
  have cont : Continuous (Function.uncurry G) :=
    k.continuous.comp ((continuous_const.max continuous_fst).mul continuous_snd)
  have family (s : I) : Tripod f g (G s) := by
    have pos := hubTime_pos.trans_le (le_max_left hubTime s)
    exact ⟨t.first, t.second, cont.uncurry_left s, t.fg, shorter_fork second pos,
      reverse_fork (shorter_fork first pos)⟩
  have shift := Tripod.turn_invariant (F := fun _ => f) (G := fun _ => g) (H := G)
    (t.first.comp continuous_snd) (t.second.comp continuous_snd) cont family
  have beginAt : G 0 = ⇑a := by
    funext u
    simp only [G, k, max_eq_left hubTime_pos.le, Path.trans_apply,
      dite_eq_left (show ((↑(hubTime * u) : ℝ)) ≤ 1/2 from unitInterval.mul_le_left)]
    apply congrArg a
    apply Subtype.ext
    change 2 * (1 / 2 * (u : ℝ)) = u
    ring
  have endAt : G 1 = ⇑k := by
    funext u
    simp only [G, max_eq_right hubTime_lt_one.le, one_mul]
  exact ⟨full, (full.turn_congr (family 1) rfl rfl endAt.symm).trans
    (shift.symm.trans ((family 0).turn_congr t rfl rfl beginAt))⟩

end ContinueArm

namespace MiddleChord

variable (M : MiddleChord D r q) (B : D.DirectBand q.c r) (A : BandChart D q.c r)
include B A

theorem boundary_joined (hx : tubeHeight (range (D.spine q.c)) x = r)
    (hy : tubeHeight (range (D.spine q.c)) y = r) (link : JoinedIn M.free x y) :
    A.cw M.left.point x M.right.point ↔ A.cw M.left.point y M.right.point := by
  let U := {p : Plane | r ≤ tubeHeight (range (D.spine q.c)) p ∧
    p ≠ M.path 0 ∧ p ≠ M.path 1}
  have include_all : {p : Plane | r < tubeHeight (range (D.spine q.c)) p} ⊆ U := by
    intro p hp
    change r < tubeHeight (range (D.spine q.c)) p at hp
    refine ⟨hp.le, ?_, ?_⟩
    · rintro rfl
      rw [M.path_start, M.left.level] at hp
      exact lt_irrefl _ hp
    · rintro rfl
      rw [M.path_end, M.right.level] at hp
      exact lt_irrefl _ hp
  have inU : M.free ⊆ U := fun _ h =>
    ⟨h.1, fun eq => h.2 ⟨0, eq.symm⟩, fun eq => h.2 ⟨1, eq.symm⟩⟩
  obtain ⟨N, hn⟩ := link
  have disj : Disjoint (range M.path) (range N) :=
    disjoint_left.mpr fun _ hp ⟨t, eq⟩ => (hn t).2 (eq.symm ▸ hp)
  obtain ⟨a,b,h₀,h₁,t₀,t₁,ea,eb,e₀,e₁,turn,sa,sb,s₀,s₁⟩ :=
    disjoint_tripods (A.exterior_between include_all fun _ h => h.1)
      M.path_continuous N.continuous (M.path_injective B)
      (fun _ ht => include_all (M.path_outside B ht)) (fun t _ => inU (hn t))
      (fun h => h.2.1 rfl) (fun h => h.2.2 rfl) disj
  rw [M.path_start] at ea
  rw [M.path_end] at eb
  rw [N.source] at e₀
  rw [N.target] at e₁
  have high : U ∪ range N ⊆ U := union_subset Subset.rfl (range_subset_iff.mpr fun t => inU (hn t))
  have read {h : I → Plane} (tr : Tripod a b h) (sub : range h ⊆ U ∪ range N)
      (level : tubeHeight (range (D.spine q.c)) (h 1) = r) :
      0 < tr.turn ↔ A.cw M.left.point (h 1) M.right.point := by
    rw [← ea, ← eb]
    exact A.exterior_turn tr (fun t => M.path_level B (sa (mem_range_self t)))
      (fun t => M.path_level B (sb (mem_range_self t)))
      (fun t => (high (sub (mem_range_self t))).1)
      (by rw [ea, M.left.level]) (by rw [eb, M.right.level]) level
  rw [← e₀, ← e₁, ← read t₀ s₀ (by rw [e₀, hx]), ← read t₁ s₁ (by rw [e₁, hy]), turn]

theorem side_boundary (level : tubeHeight (range (D.spine q.c)) x = r)
    (off : x ∉ range M.path) : M.side A x ↔ A.cw M.left.point x M.right.point := by
  refine ⟨?_, fun cw => ⟨x, JoinedIn.refl ⟨level.ge, off⟩, level, cw⟩⟩
  rintro ⟨p, link, hp, cw⟩
  exact (M.boundary_joined B A level hp link).mpr cw

/-- Every point off the chord in the closed exterior can reach the
boundary without crossing the chord or entering the open band. -/
theorem access (hz : z ∈ M.free) :
    ∃ p : Plane, JoinedIn M.free z p ∧ tubeHeight (range (D.spine q.c)) p = r := by
  have low : tubeHeight (range (D.spine q.c)) (A.H 0) < r := by
    have lt : ‖A.H.symm (A.H 0)‖ < r := by simpa using A.pos
    exact ((A.inBand _).mp lt.le).lt_of_ne (mt (A.boundary _).mpr lt.ne)
  have poly : Polyline M.path := (D.poly q.f).clipped (M.faces.order B q.off).2
  obtain ⟨w, avoid⟩ := poly.joined_compl M.path_continuous (M.path_injective B) hz.2
    (show A.H 0 ∉ range M.path from fun h => low.not_ge (M.path_level B h))
  let height := fun t : I => tubeHeight (range (D.spine q.c)) (w t)
  have cont : Continuous height :=
    (tubeHeight_continuous (isCompact_range (D.spine_continuous q.c)) (range_nonempty _)).comp
      (OnePoint.continuous_coe.comp w.continuous)
  have lo : height 1 ≤ r := by unfold height; rw [w.target]; exact low.le
  have hi : r ≤ height 0 := by unfold height; rw [w.source]; exact hz.1
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' zero_le_one cont.continuousOn ⟨lo, hi⟩
  have compact : IsCompact {u | height u = r} :=
    (isClosed_eq cont continuous_const).isCompact
  obtain ⟨s, first⟩ := compact.exists_isLeast ⟨t, ht⟩
  refine ⟨w s, ⟨⟨⟨w ∘ chordTime 0 s, w.continuous.comp (chordTime_continuous ..)⟩,
    by simp, by simp⟩, fun v => ?_⟩, first.1⟩
  let u := chordTime 0 s v
  refine ⟨show r ≤ height u from ?_, avoid u⟩
  by_contra! lt
  obtain ⟨j, hj, eq⟩ := intermediate_value_Icc' unitInterval.nonneg'
    cont.continuousOn (show r ∈ Icc (height u) (height 0) from ⟨lt.le, hi⟩)
  have us : u ≤ s :=
    (uIcc_of_le unitInterval.nonneg' ▸ chordTime_mem 0 s v : u ∈ Icc 0 s).2
  have same := le_antisymm (us.trans (first.2 eq)) hj.2
  exact lt.ne (same ▸ eq)

theorem side_at_access (hp : tubeHeight (range (D.spine q.c)) x = r)
    (link : JoinedIn M.free z x) : M.side A z ↔ A.cw M.left.point x M.right.point := by
  rw [M.side_joined A link]
  obtain ⟨w, good⟩ := link
  exact M.side_boundary B A hp (w.target ▸ (good 1).2)

theorem exterior_disjoint {N : I → Plane} (ct : Continuous N)
    (ext : ∀ t, r ≤ tubeHeight (range (D.spine q.c)) (N t))
    (start : tubeHeight (range (D.spine q.c)) (N 0) = r)
    (stop : tubeHeight (range (D.spine q.c)) (N 1) = r)
    (disj : Disjoint (range M.path) (range N)) :
    A.cw M.left.point (N 0) M.right.point ↔ A.cw M.left.point (N 1) M.right.point :=
  M.boundary_joined B A start stop
    ⟨⟨⟨N, ct⟩, rfl, rfl⟩, fun t => ⟨ext t, fun h => disjoint_left.mp disj h (mem_range_self t)⟩⟩

/-- The arm going off the chord is in the middle of the tripod. Its
endpoint can be interior. The clockwise boundary convention gives the
negative turn for the selected side. -/
theorem side_turn {N : I → Plane} {i : I}
    (tr : Tripod (M.half i false) N (M.half i true))
    (ext : ∀ t, r ≤ tubeHeight (range (D.spine q.c)) (N t)) :
    M.side A (N 1) ↔ tr.turn < 0 := by
  have off : N 1 ∉ range M.path := by
    rintro ⟨u, eq⟩
    rcases le_total u i with h | h
    · obtain ⟨v, hv⟩ := (show u ∈ range (chordTime i 0) by
        rw [chordTime_range, uIcc_of_ge unitInterval.nonneg']
        exact ⟨unitInterval.nonneg', h⟩)
      exact one_ne_zero (tr.fg.2 v 1 ((congrArg M.path hv).trans eq)).2
    · obtain ⟨v, hv⟩ := (show u ∈ range (chordTime i 1) by
        rw [chordTime_range, uIcc_of_le unitInterval.le_one']
        exact ⟨h, unitInterval.le_one'⟩)
      exact one_ne_zero (tr.gh.2 1 v ((congrArg M.path hv).trans eq).symm).1
  obtain ⟨p, link, level⟩ := M.access B A ⟨ext 1, off⟩
  rw [M.side_at_access B A level link]
  obtain ⟨w, hw⟩ := link
  let n : Path (N 0) (N 1) := ⟨⟨N, tr.second⟩, rfl, rfl⟩
  have rev : Tripod (M.half i false) (M.half i true) n :=
    ⟨tr.first, tr.third, tr.second, reverse_fork tr.hf, reverse_fork tr.gh, reverse_fork tr.fg⟩
  have avoid (b : Bool) (t : I) : w t ∉ range (M.half i b) :=
    fun ⟨v, eq⟩ => (hw t).2 (eq ▸ M.half_mem i b v)
  obtain ⟨whole, turn⟩ := rev.append_third w (avoid false) (avoid true)
  have outside (t : I) : r ≤ tubeHeight (range (D.spine q.c)) ((n.trans w) t) := by
    rw [Path.trans_apply]
    split
    · exact ext _
    · exact (hw _).1
  have read := A.exterior_turn whole (M.half_exterior B i false)
    (M.half_exterior B i true) outside (by rw [M.half_left, M.left.level])
    (by rw [M.half_right, M.right.level]) (by rw [(n.trans w).target, level])
  rw [M.half_left, M.half_right, (n.trans w).target, turn, tr.swap_turn rev, neg_pos] at read
  exact read.symm

theorem side_germ {N : I → Plane} {i : I} {u v w : Plane}
    (tr : Tripod (M.half i false) N (M.half i true))
    (ext : ∀ t, r ≤ tubeHeight (range (D.spine q.c)) (N t))
    (left : StartsToward (M.half i false) 0 1 u) (arm : StartsToward N 0 1 v)
    (right : StartsToward (M.half i true) 0 1 w) :
    M.side A (N 1) ↔ ¬CycleCW u v w := by
  rw [M.side_turn B A tr ext, ← tr.germ_turn left arm right, not_lt]
  exact ⟨le_of_lt, fun le => le.lt_of_ne tr.turn_ne_zero⟩

variable {N : I → Plane} {i t : I} {d u : Plane}

/-- For a single passage across the chord, the incoming endpoint is
on its selected side exactly for a positive oriented crossing. Either
endpoint may be an interior vertex instead of a boundary point. -/
theorem side_crossing (ct : Continuous N)
    (ext : ∀ j, r ≤ tubeHeight (range (D.spine q.c)) (N j))
    (hi : i ∈ Ioo (0 : I) 1) (ht : t ∈ Ioo (0 : I) 1) (hit : M.path i = N t)
    (only : ∀ j, N j ∈ range M.path → j = t)
    (left : StartsToward (M.half i false) 0 1 (-d))
    (right : StartsToward (M.half i true) 0 1 d)
    (back : StartsToward N t 0 (-u)) (next : StartsToward N t 1 u) :
    (M.side A (N 0) ↔ CycleCW (-d) u d) ∧ (M.side A (N 1) ↔ ¬CycleCW (-d) u d) := by
  have tr {j : I} (ne : t ≠ j) :
      Tripod (M.half i false) (N ∘ chordTime t j) (M.half i true) :=
    branch_tripod M.path_continuous ct (M.path_injective B) hi ne hit (fun a _ => only a)
  constructor
  · have a := tr ht.1.ne'
    have b : Tripod (M.half i false) (M.half i true) (N ∘ chordTime t 0) :=
      ⟨a.first, a.third, a.second, reverse_fork a.hf, reverse_fork a.gh, reverse_fork a.fg⟩
    have read := M.side_turn B A a (fun _ => ext _)
    rw [Function.comp_apply, chordTime_one, ← neg_pos, ← a.swap_turn b,
      b.germ_turn left right (back.on_segment ht.1.ne')] at read
    have same : CycleCW (-d) d (-u) ↔ CycleCW d (-u) (-d) :=
      ⟨fun h => h.rotate, fun h => h.rotate.rotate⟩
    rw [read, same, cycle_opposite_iff]
    have rev := cycle_opposite_iff (-d) (-u)
    rw [neg_neg, show det (-d) (-u) = det d u by simp [det]] at rev
    exact rev
  · have read := M.side_germ B A (tr ht.2.ne) (fun _ => ext _)
      left (next.on_segment ht.2.ne) right
    rwa [Function.comp_apply, chordTime_one] at read

theorem exterior_crossing (ct : Continuous N)
    (ext : ∀ j, r ≤ tubeHeight (range (D.spine q.c)) (N j))
    (start : tubeHeight (range (D.spine q.c)) (N 0) = r)
    (stop : tubeHeight (range (D.spine q.c)) (N 1) = r)
    (hi : i ∈ Ioo (0 : I) 1) (ht : t ∈ Ioo (0 : I) 1) (hit : M.path i = N t)
    (only : ∀ j, N j ∈ range M.path → j = t)
    (left : StartsToward (M.half i false) 0 1 (-d))
    (right : StartsToward (M.half i true) 0 1 d)
    (back : StartsToward N t 0 (-u)) (next : StartsToward N t 1 u) :
    (A.cw M.left.point (N 0) M.right.point ↔ CycleCW (-d) u d) ∧
    (A.cw M.left.point (N 1) M.right.point ↔ ¬CycleCW (-d) u d) := by
  rw [← M.side_boundary B A start (mt (only 0) ht.1.ne),
    ← M.side_boundary B A stop (mt (only 1) ht.2.ne')]
  exact M.side_crossing B A ct ext hi ht hit only left right back next

end MiddleChord

end Db666.D2Geometry
