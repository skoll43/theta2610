import D2Approximation
import D2SystemFans
import D2StraightFan

/-!
# Straightening all alternating crossings

The supports of the successive changes avoid all other marks. They can
be made arbitrarily small. The second polygonal approximation preserves
the new affine germs. Choosing a single tolerance for the final drawing
also preserves all original turns, even at marks outside the chosen set.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

namespace ArcSystem

variable {E : Type} [Finite E] (A : ArcSystem E)

omit [Finite E] in
theorem node_mark {e : E} {t : I} (h : A.Node (A.f e t)) : t ∈ A.mesh e := by
  obtain ⟨d,u,hu,eq⟩ := h
  by_cases ne : e = d
  · subst d
    exact A.inj _ eq ▸ hu
  exact A.hit ne eq.symm

private theorem free_radius (p : Plane) {ε : ℝ} (pos : 0 < ε) :
    ∃ r ∈ Ioo 0 ε, ∀ q, A.Node q → q ≠ p → r < dist q p := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ {q | A.Node q}, q ≠ p → r < dist q p := by
    refine (eventually_all_finite A.nodes_finite).mpr fun q _ =>
      eventually_imp_distrib_left.mpr fun ne => ?_
    exact eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (dist_pos.mpr ne))
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT pos)).and h).exists

private theorem flatten
    {X : Set Plane} (fin : X.Finite) (nodes : ∀ p ∈ X, A.Node p)
    (fans : ∀ p ∈ X, LocalFan A.f p) {ε : ℝ} (pos : 0 < ε) :
    ∃ F, A.Approx F ε ∧
      (∀ e t, A.f e t ∈ X → AffineAt (F e) t) ∧
      ∀ e, ∀ t ∈ A.mesh e, A.f e t ∉ X → F e =ᶠ[𝓝 t] A.f e := by
  induction X, fin using Set.Finite.induction_on generalizing ε with
  | empty =>
    exact ⟨A.f,⟨A.cont,fun _ _ _ _ => Iff.rfl,fun _ _ _ => rfl,
      fun _ _ => by simpa using pos⟩,fun _ _ h => h.elim,fun _ _ _ _ => .refl ..⟩
  | @insert p X fresh _ ih =>
    obtain ⟨F,h,flat,untouched⟩ :=
      ih (fun q hq => nodes q (mem_insert_of_mem _ hq))
        (fun q hq => fans q (mem_insert_of_mem _ hq)) (half_pos pos)
    have node := nodes p (mem_insert _ _)
    have at_p : LocalFan F p := by
      obtain ⟨v,ne,ord,vis⟩ := fans p (mem_insert _ _)
      refine ⟨v,ne,ord,?_⟩
      intro e t hit
      have old := (h.fiber node e t).mp hit
      have mark := A.node_mark (e := e) (t := t) (old.symm ▸ node)
      obtain ⟨i,j,opp,loc⟩ := vis e t old
      exact ⟨i,j,opp,(untouched e t mark (old.symm ▸ fresh)).trans loc⟩
    obtain ⟨r,hr,sep⟩ := A.free_radius p (half_pos pos)
    obtain ⟨G,ct,same,close,fixed,germ⟩ := at_p.straighten h.cont hr.1
    have avoid (e : E) (t : I) (mark : t ∈ A.mesh e) (ne : A.f e t ≠ p) :
        G e =ᶠ[𝓝 t] F e := by
      have gt : r < dist (F e t) p := by
        rw [h.fix e t mark]
        exact sep _ ⟨e,t,mark,rfl⟩ ne
      have c : Continuous (fun z => dist (F e z) p) := (h.cont e).dist continuous_const
      filter_upwards [(c.tendsto t).eventually (lt_mem_nhds gt)] with z hz
      exact fixed _ _ (le_of_lt hz)
    have next : h.system.Approx G (ε / 2) := by
      refine ⟨ct,same,?_,fun e t => (close e t).trans hr.2⟩
      intro e t mark
      by_cases atP : A.f e t = p
      · have hit := (h.fiber node e t).mpr atP
        exact (germ e t hit).1.trans hit.symm
      exact (avoid e t mark atP).eq_of_nhds
    refine ⟨G,(h.trans next).mono (le_of_eq (add_halves ε)),?_,?_⟩
    · intro e t ht
      rcases mem_insert_iff.mp ht with atP | inX
      · exact (germ e t ((h.fiber node e t).mpr atP)).2
      have ne : A.f e t ≠ p := fun eq => fresh (eq ▸ inX)
      exact (flat e t inX).congr (avoid e t (A.node_mark (nodes _ (mem_insert_of_mem _ inX))) ne)
    · intro e t mark outside
      have miss := not_or.mp (mt mem_insert_iff.mpr outside)
      exact (avoid e t mark miss.1).trans (untouched e t mark miss.2)

/-- Prescribe precisely the marks that must become straight passages.
The remaining vertices may have arbitrary valence. -/
theorem regularize {X : Set Plane} (nodes : ∀ p ∈ X, A.Node p)
    (order : ∀ p ∈ X, A.Alternates p) {ε : ℝ} (pos : 0 < ε) :
    ∃ F, A.Approx F ε ∧ (∀ e, Nonempty (Polyline (F e))) ∧ A.SameTurns F ∧
      ∀ e t, A.f e t ∈ X → AffineAt (F e) t := by
  obtain ⟨δ,hd,stable⟩ := A.stable_turns
  let η := min ε δ / 3
  have small : 0 < η := div_pos (lt_min pos hd) (by norm_num)
  obtain ⟨F,f,poly,turns⟩ := A.polygonal_turns small
  have fin := A.nodes_finite.subset (show X ⊆ {p | A.Node p} from fun _ => nodes _)
  have centers (p) (hp : p ∈ X) : f.system.Node p := by
    obtain ⟨e,t,ht,rfl⟩ := nodes p hp
    exact ⟨e,t,ht,f.fix e t ht⟩
  have fans (p) (hp : p ∈ X) : LocalFan f.system.f p :=
    (order p hp).localFan poly f.inj turns (f.fiber (nodes p hp))
  obtain ⟨G,g,flat,_⟩ := f.system.flatten fin centers fans small
  obtain ⟨H,h,pl,keep⟩ := g.system.polygonal_approx small
  have eq : η + η + η = min ε δ := by unfold η; ring
  have total : A.Approx H (min ε δ) := (f.trans (g.trans h)).mono eq.le
  refine ⟨H,total.mono (min_le_left ..),pl,
    stable H total.cont total.same (total.mono (min_le_right ..)).close,?_⟩
  intro e t ht
  have mark := A.node_mark (nodes _ ht)
  have atF : f.system.f e t ∈ X := by
    change F e t ∈ X
    rwa [f.fix e t mark]
  have line := flat e t atF
  exact line.congr (keep e t mark line)

end ArcSystem
end Db666.D2Geometry
