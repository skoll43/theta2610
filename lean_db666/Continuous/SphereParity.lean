import KIdentity
import SphereCut

/-!
# The parity form of K2 from the two end indicators

The proof uses the cyclic order only at the two ends of the second chord.
The other inputs to the traversal come from the exterior geometry of the
crossings, independently of any normalization of the pole rotations.
-/

open Set
open scoped unitInterval Classical

namespace Db666.D2Geometry.KChord

open D2Plane ContinuousCrossingOrder Theta2610Encoder KSignedSum KIntersection

private theorem trace_parity {a b : Bool} {xs : List ℤ} (tr : D2Pair.SideTrace a xs b) :
    decide (xs.length % 2 = 1) = (a ^^ b) := by
  have step (n : ℕ) : decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  induction tr with
  | same a => cases a <;> rfl
  | positive _ ih | negative _ ih => simp [step, ih]

private theorem four_parity (active : Slot → Prop) [DecidablePred active] (events : Slot → List ℤ)
    (positive : Slot → Bool)
    (spec : ∀ s, events s = if active s then [D2Pair.sign (positive s)] else []) :
    ((decide (active (true,true)) ^^ decide (active (true,false))) ^^
      (decide (active (false,true)) ^^ decide (active (false,false)))) =
      decide ((slots.flatMap events).length % 2 = 1) := by
  have count (s : Slot) : (events s).length = (decide (active s)).toNat := by
    rw [spec]
    by_cases hs : active s <;> simp [hs]
  have xor4 : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
      decide ((a.toNat + (b.toNat + (c.toNat + d.toNat))) % 2 = 1) := by decide
  simp only [slots, List.flatMap_cons, List.flatMap_nil, List.length_append, count,
    List.length_nil, Nat.add_zero]
  exact xor4 _ _ _ _

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Edge} {r : ℝ}
section Sides

variable (L N : KChord D e r) (ex : ExactArcs T) (v : L.first.v ≠ N.first.v)
    (B : D.KAdapted e r) (C : CrossBlocks D) (A : KChart D e r) (i : Bool → Bool)
    (sides : ∀ b, A.cw L.first.point (N.pick (!b)).point L.last.point ↔ i b = true)

include ex v B sides

/-- The endpoint of the second chord can be reached from an extreme
event without crossing the first chord again. Its side follows from the
tripod at that event and the given interpretation of the indicator. -/
private theorem extreme_side {s : Slot} (h : L.active N C.bandPrimary s) (b : Bool)
    (clear : ∀ a, L.active N C.bandPrimary a →
      L.time N a ∈ uIcc (L.time N s) (if b then 1 else 0) → L.time N a = L.time N s) :
    i b = true ↔ L.positive N C s ≠ b := by
  have keep : Agrees 1939 C.bandPrimary C.bandPrimary := fun _ _ => rfl
  obtain ⟨hit,left,right⟩ := L.at_times N ex v B keep h
  obtain ⟨hi,di,fi⟩ := L.directions N B ex C (s := s) h.1 left
  obtain ⟨ht,dt,ft⟩ := L.directions_swap N B ex C (s := s) h.1 right
  let stop : I := if b then 1 else 0
  have port : N.path stop = (N.pick (!b)).point := by
    cases b
    · exact N.path_start
    · exact N.path_end
  have ne : L.time N s ≠ stop := by cases b; exact ht.1.ne'; exact ht.2.ne
  have only (u : I) (hu : u ∈ uIcc (L.time N s) stop) (onPath : N.path u ∈ range L.path) :
      u = L.time N s := by
    by_contra diff
    refine L.no_contact N ex v B keep (u := u) (fun a ha eq => ?_) onPath
    exact diff (eq.symm.trans (clear a ha (eq.symm ▸ hu)))
  have tr := branch_tripod L.path_continuous N.path_continuous (L.path_injective ex)
    hi ne hit only
  have d : StartsToward N.path (L.time N s) stop (orientRay b (N.direction L C s.swap)) := by
    cases b
    · exact dt ht.1
    · exact ft ht.2
  have read := A.exterior_cw tr (fun _ => L.path_exterior _) (fun _ => N.path_exterior _)
    (fun _ => L.path_exterior _) (by simp [L.path_start,L.first.level])
    (by simp [port,(N.pick (!b)).level]) (by simp [L.path_end,L.last.level])
    ((di hi.1).on_segment hi.1.ne') (d.on_segment ne) ((fi hi.2).on_segment hi.2.ne)
  simp only [Function.comp_apply,chordTime_one,L.path_start,L.path_end,port] at read
  rw [L.event_cycle N C (s := s) h.1 b] at read
  have xy := L.ports_ne N v true (!b)
  have yz := (L.ports_ne N v false (!b)).symm
  have inj := KPortAt.point_injective B.sep ex
  rw [← sides b, Ne, ← read]
  exact ⟨A.cw_asymm, fun no =>
    (A.cw_trichotomy L.first.level (N.pick (!b)).level L.last.level (inj.ne xy)
      (inj.ne yz) (inj.ne L.ends_ne.symm)).resolve_right no⟩

/-- The parity is independent of the order in which the four candidate
pairs are enumerated. Only active pairs contribute a change of side. -/
theorem parity_of_sides :
    ((decide (L.active N C.bandPrimary (true,true)) ^^
      decide (L.active N C.bandPrimary (true,false))) ^^
      (decide (L.active N C.bandPrimary (false,true)) ^^
      decide (L.active N C.bandPrimary (false,false)))) = (i false ^^ i true) := by
  have keep : Agrees 1939 C.bandPrimary C.bandPrimary := fun _ _ => rfl
  have all (s : Slot) : s ∈ slots := by revert s; decide
  let events (s : Slot) :=
    if L.active N C.bandPrimary s then [D2Pair.sign (L.positive N C s)] else []
  have empty (off : ∀ s ∈ slots, ¬L.active N C.bandPrimary s) : i false = i true := by
    have disjoint := (L.no_events N ex v B keep).mp (fun s => off s (all s))
    exact Bool.eq_iff_iff.mpr
      (((sides false).symm.trans (L.disjoint_sides N ex A disjoint)).trans (sides true))
  have first (s : Slot) (_ : s ∈ slots) (h : L.active N C.bandPrimary s)
      (gap : ∀ a ∈ slots, L.active N C.bandPrimary a → L.time N a ∉ Ioo 0 (L.time N s)) :
      i false = L.positive N C s := by
    apply Bool.eq_iff_iff.mpr
    rw [L.extreme_side N ex v B C A i sides h false ?_, Ne, Bool.not_eq_false]
    intro a ha
    rw [ite_eq_right Bool.false_ne_true,uIcc_of_ge unitInterval.nonneg']
    intro mem
    exact mem.2.eq_or_lt.resolve_right fun lt =>
      gap a (all a) ha ⟨(L.event_interior N ex v B keep ha).1, lt⟩
  have last (s : Slot) (_ : s ∈ slots) (h : L.active N C.bandPrimary s)
      (gap : ∀ a ∈ slots, L.active N C.bandPrimary a → L.time N a ∉ Ioo (L.time N s) 1) :
      (!L.positive N C s) = i true := by
    symm
    apply Bool.eq_iff_iff.mpr
    rw [L.extreme_side N ex v B C A i sides h true ?_, Ne, Bool.not_eq_true, Bool.not_eq_true']
    intro a ha
    rw [ite_eq_left rfl,uIcc_of_le unitInterval.le_one']
    intro mem
    exact (mem.1.eq_or_lt.resolve_right fun lt =>
      gap a (all a) ha ⟨lt,(L.event_interior N ex v B keep ha).2⟩).symm
  obtain ⟨order,perm,_,tr⟩ := k_travel slots (L.active N C.bandPrimary) (L.time N)
    (L.positive N C) events (i false) (i true) (by decide)
    (fun _ _ h => L.event_interior N ex v B keep h)
    (fun _ _ h _ _ k ne => L.time_ne N ex v B keep h k ne)
    (fun _ _ => rfl) empty first last
    (fun _ _ h _ _ k lt gap => L.consecutive N ex v B keep h k lt fun s => gap s (all s))
  rw [four_parity (L.active N C.bandPrimary) events (L.positive N C) (fun _ => rfl),
    ← (perm.flatMap_right events).length_eq]
  exact trace_parity tr

end Sides

/-- For the cut on edge zero, the pole at the tail suffices to read
both indicators. No rotation at the other pole is assumed. -/
theorem first_parity (L N : KChord D (0 : Edge) r) (ex : ExactArcs T) (v : L.first.v ≠ N.first.v)
    (B : D.KAdapted (0 : Edge) r) (poles : D.FirstPole) (C : CrossBlocks D) :
    ((decide (L.active N C.bandPrimary (true,true)) ^^
      decide (L.active N C.bandPrimary (true,false))) ^^
      (decide (L.active N C.bandPrimary (false,true)) ^^
      decide (L.active N C.bandPrimary (false,false)))) =
      (L.indicator N C false ^^ L.indicator N C true) := by
  obtain ⟨A⟩ := B.chart
  apply L.parity_of_sides N ex v B C A (L.indicator N C)
  intro b
  exact A.first_slots B ex poles C L.first (N.pick (!b)) L.last
    (L.ports_ne N v true (!b)) (L.ports_ne N v false (!b)).symm L.ends_ne.symm

end Db666.D2Geometry.KChord
