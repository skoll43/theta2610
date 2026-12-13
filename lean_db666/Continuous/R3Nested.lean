import R3SixEnds

/-!
# The spans between the six cuts stay near the triangle

The part between first and last visits may leave the smaller square.
For each selected edge the preimage of the triangle is an interval.
On the compact set of spans that leave a prescribed open neighborhood,
the larger of the two endpoint levels therefore has minimum above one.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid}

private theorem side_times {e x y : Edge} (hx : Cross e x) (hy : Cross e y)
    (keep : side A e x y hx hy ⊆ triangle A ht)
    (cover : triangle A ht ⊆ side A e x y hx hy ∪ range (A.path x) ∪ range (A.path y)) :
    ∃ l h : I, ∀ s, A.path e s ∈ triangle A ht ↔ s ∈ uIcc l h := by
  refine ⟨(Concrete.parameters U).crossingParameter _ _ hx,
    (Concrete.parameters U).crossingParameter _ _ hy,fun s => ⟨?_,fun h => keep ⟨s,h,rfl⟩⟩⟩
  intro hit
  rcases cover hit with (⟨u,hu,eq⟩ | ⟨u,eq⟩) | ⟨u,eq⟩
  · exact A.injective e eq ▸ hu
  · rw [Patch.time_from_meet A hx (s := s) (u := u) eq.symm]
    exact left_mem_uIcc
  · rw [Patch.time_from_meet A hy (s := s) (u := u) eq.symm]
    exact right_mem_uIcc

/-- Even without a freeness condition, neither of the other sides can
meet the selected edge again, since all three pairs are independent. -/
theorem triangle_times (A : Chart U) {t : Triple} (ht : t.Valid) (i : Strand) :
    ∃ l h : I, ∀ s, A.path (label t i) s ∈ triangle A ht ↔ s ∈ uIcc l h := by
  have rev {x y : Edge} (c : Cross x y) : Cross y x :=
    (theta2610SimpleGraph.mustCross_symm _ _).trans c
  cases i
  · refine side_times (ht := ht) ht.2.2.1 ht.2.2.2.1 (fun _ h => .inl (.inl h)) ?_
    rintro _ ((a|b)|c)
    · exact .inl (.inl a)
    · exact .inl (.inr (image_subset_range _ _ b))
    · exact .inr (image_subset_range _ _ c)
  · refine side_times (ht := ht) (rev ht.2.2.1) ht.2.2.2.2 (fun _ h => .inl (.inr h)) ?_
    rintro _ ((a|b)|c)
    · exact .inl (.inr (image_subset_range _ _ a))
    · exact .inl (.inl b)
    · exact .inr (image_subset_range _ _ c)
  · refine side_times (ht := ht) (rev ht.2.2.2.1) (rev ht.2.2.2.2) (fun _ h => .inr h) ?_
    rintro _ ((a|b)|c)
    · exact .inl (.inr (image_subset_range _ _ a))
    · exact .inr (image_subset_range _ _ b)
    · exact .inl (.inl c)

private theorem compact_span (f : I → ℝ) (cf : Continuous f) (low : ∀ s, 1 ≤ f s)
    {N : Set I} (op : IsOpen N)
    (between : ∀ a b s, f a = 1 → f b = 1 → s ∈ Icc a b → s ∈ N) :
    ∀ᶠ r : ℝ in 𝓝[>] 1, ∀ a b, f a ≤ r → f b ≤ r → Icc a b ⊆ N := by
  let K : Set (I × I × I) :=
    {w | w.1 ≤ w.2.2} ∩ {w | w.2.2 ≤ w.2.1} ∩ {w | w.2.2 ∉ N}
  have ck : IsClosed K :=
    ((isClosed_le continuous_fst continuous_snd.snd).inter
      (isClosed_le continuous_snd.snd continuous_snd.fst)).inter
        (op.isClosed_compl.preimage continuous_snd.snd)
  let height (w : I × I × I) := max (f w.1) (f w.2.1)
  have cont : Continuous height :=
    (cf.comp continuous_fst).max (cf.comp continuous_snd.fst)
  have far : ∀ᶠ r : ℝ in 𝓝[>] 1, ∀ w ∈ K, r < height w := by
    by_cases ne : K.Nonempty
    · obtain ⟨w,hw,least⟩ := ck.isCompact.exists_isMinOn ne cont.continuousOn
      have lt : 1 < height w := by
        by_contra! le
        obtain ⟨ha,hb⟩ := max_le_iff.mp le
        exact hw.2 (between w.1 w.2.1 w.2.2 (ha.antisymm (low _)) (hb.antisymm (low _)) hw.1)
      filter_upwards [Ioo_mem_nhdsGT lt] with r hr z hz
      exact hr.2.trans_le (least hz)
    exact Eventually.of_forall fun _ w hw => (ne ⟨w,hw⟩).elim
  filter_upwards [far] with r hr a b ha hb s hs
  by_contra out
  exact (hr (a,b,s) ⟨hs,out⟩).not_ge (max_le ha hb)

namespace Square

variable (S : Square A ht)

/-- Control every pair of visits, without having to choose the six
cut points or assuming the path stays in the smaller square. -/
theorem span_control (N : Strand → Set I) (op : ∀ i, IsOpen (N i))
    (cover : ∀ i s, A.path (label t i) s ∈ triangle A ht → s ∈ N i) :
    ∀ᶠ r : ℝ in 𝓝[>] 1, ∀ i a b,
      ‖S.F (A.path (label t i) a)‖ ≤ r → ‖S.F (A.path (label t i) b)‖ ≤ r →
        Icc a b ⊆ N i := by
  have each (i : Strand) : ∀ᶠ r : ℝ in 𝓝[>] 1, ∀ a b,
      ‖S.F (A.path (label t i) a)‖ ≤ r → ‖S.F (A.path (label t i) b)‖ ≤ r →
        Icc a b ⊆ N i := by
    obtain ⟨l,h,side⟩ := triangle_times A ht i
    refine compact_span (fun s => ‖S.F (A.path (label t i) s)‖)
      (S.F.continuous.comp (A.continuous _)).norm
      (fun s => S.one_le (mem_iUnion.mpr ⟨label t i,mem_range_self s⟩)) (op i) ?_
    intro a b s ha hb hs
    have left := (side a).mp ((S.boundary _).mp ha)
    have right := (side b).mp ((S.boundary _).mp hb)
    exact cover i s ((side s).mpr ⟨left.1.trans hs.1,hs.2.trans right.2⟩)
  filter_upwards [each .up,each .down,each .middle] with r u d m i
  cases i
  · exact u
  · exact d
  · exact m

theorem span_times (N : Strand → Set I) (op : ∀ i, IsOpen (N i))
    (cover : ∀ i s, A.path (label t i) s ∈ triangle A ht → s ∈ N i) :
    ∀ᶠ r : ℝ in 𝓝[>] 1, ∀ T : SixEnds S r, ∀ i s,
      s ∈ Icc (T.lo i) (T.hi i) → s ∈ N i := by
  filter_upwards [S.span_control N op cover] with r hr T i s hs
  exact hr i _ _ (T.left_level i).le (T.right_level i).le hs

/-- Uniform nesting for the entire central portion on every strand. -/
theorem nested {R : ℝ} (hR : 1 < R) :
    ∀ᶠ r : ℝ in 𝓝[>] 1, ∀ T : SixEnds S r, ∀ i s,
      s ∈ Icc (T.lo i) (T.hi i) → ‖S.F (A.path (label t i) s)‖ < R :=
  S.span_times (fun i => {s | ‖S.F (A.path (label t i) s)‖ < R})
    (fun i => isOpen_lt (S.F.continuous.comp (A.continuous (label t i))).norm continuous_const)
    (fun _ _ h => ((S.boundary _).mpr h).trans_lt hR)

end Square
end Db666.R3
