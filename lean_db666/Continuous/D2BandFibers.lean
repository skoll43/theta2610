import D2BandReadings

/-!
# Ownership and classification of boundary ports

A level point on the drawing belongs to a single residual edge.
Its piece contains a unique contact with the cut path. The label records
either the incident vertex or the crossed arm and the side of the
crossing in the stored parametrization of the residual edge.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {h : S.Point → ℝ} {r : ℝ}
variable {p : S.Point} {f e : Fin G.numEdges} {z t : I}

omit [TopologicalSpace S.Point] in
private theorem meeting_cases (ne : f ≠ e) (hf : OnEdge T f p) (he : OnEdge T e p) :
    (∃ v, Incident G f v ∧ p = T.vertexPos v) ∨
    (G.mustCross f e = true ∧ S.crossesTransverselyAt (T.edgeArc f) (T.edgeArc e) p) := by
  have ends : Ends G e (G.endpoints e).1 (G.endpoints e).2 := .inl rfl
  obtain ⟨q, contact⟩ := contact_exists T ne ends
  obtain rfl := (contact.unique p).mp ⟨hf, he⟩
  by_cases first : Incident G f (G.endpoints e).1
  · exact .inl ⟨_, first, contact.hub.mpr first⟩
  by_cases last : Incident G f (G.endpoints e).2
  · exact .inl ⟨_, last, contact.corner.mpr last⟩
  have cross := contact.crossing.mpr ⟨first, last⟩
  refine .inr ⟨?_, cross⟩
  cases hc : G.mustCross f e with
  | true => rfl
  | false => exact (T.adj_no_interior_intersection f e _ ne hc
      (S.transverse_in_interior _ _ _ cross)).elim

namespace Adapted

theorem toBandCut (B : Adapted P c h r) : BandCut P c h r :=
  ⟨B.width, B.path_in, B.outside, B.legs, B.chords⟩

theorem port_off_path (B : Adapted P c h r) (hp : h p = r) : ¬ c.OnPath T p := by
  intro path
  have inside := B.path_in path
  rw [B.disks.interior_in] at inside
  exact hp.not_lt inside

theorem port_residual (B : Adapted P c h r) (hp : h p = r) (hf : OnEdge T f p) :
    c.Residual f :=
  ⟨fun eq => B.port_off_path hp (.inl (eq ▸ hf)),
   fun eq => B.port_off_path hp (.inr (eq ▸ hf))⟩

theorem port_edge_eq (B : Adapted P c h r) (hp : h p = r)
    (hf : OnEdge T f p) (he : OnEdge T e p) : f = e := by
  by_contra ne
  apply hp.symm.not_lt
  apply B.outside
  rcases meeting_cases ne hf he with ⟨v, _, eq⟩ | ⟨_, cross⟩
  · have off : ¬ c.OnPath T (T.vertexPos v) := eq ▸ B.port_off_path hp
    rw [c.vertex_on_path] at off
    exact .inl ⟨v, fun h => off (.inl h), fun h => off (.inr (.inl h)),
      fun h => off (.inr (.inr h)), eq⟩
  · exact .inr ⟨f, e, B.port_residual hp hf, B.port_residual hp he, cross⟩

/-- Uniqueness is among all edge-parameter pairs of the original drawing. -/
theorem owner_unique (B : Adapted P c h r) (exactArcs : ExactArcs T)
    (hp : h p = r) (on : ∃ f, OnEdge T f p) :
    ∃! w : Fin G.numEdges × I, P.edgePath w.1 w.2 = p := by
  obtain ⟨f, hf⟩ := on
  obtain ⟨u, hu⟩ := (range_iff P exactArcs f p).mpr hf
  refine ⟨(f,u), hu, ?_⟩
  rintro ⟨e, v⟩ hv
  have eq := B.port_edge_eq hp ((range_iff P exactArcs e p).mp ⟨v, hv⟩) hf
  subst e
  exact Prod.ext rfl (P.injective f (hv.trans hu.symm))

end Adapted

structure BandFiber (P : ParameterizedEdges T) (c : Cut G) (h : S.Point → ℝ)
    (r : ℝ) (f : Fin G.numEdges) (z t : I) : Prop where
  residual : c.Residual f
  level : h (P.edgePath f z) = r
  contact : c.OnPath T (P.edgePath f t)
  piece : ∃ a b, Piece (h ∘ P.edgePath f) r t a b ∧ z ∈ Icc a b

/-- Even an interior point of the band cannot be covered by pieces
at two distinct contacts of the same edge. -/
theorem BandCut.same_contact (B : BandCut P c h r) (exactArcs : ExactArcs T)
    (hf : c.Residual f) {u : I}
    (first : c.OnPath T (P.edgePath f u)) (second : c.OnPath T (P.edgePath f t))
    (left : ∃ a b, Piece (h ∘ P.edgePath f) r u a b ∧ z ∈ Icc a b)
    (right : ∃ a b, Piece (h ∘ P.edgePath f) r t a b ∧ z ∈ Icc a b) : u = t := by
  have on (v : I) := (range_iff P exactArcs f _).mp ⟨v, rfl⟩
  by_cases hub : Incident G f c.u
  · have only := c.hub_only T hf hub
    exact P.injective f (((only _).mp ⟨on u, first⟩).trans
      ((only _).mp ⟨on t, second⟩).symm)
  obtain ⟨x, y, i, j, l, d, pair, code, _⟩ := B.chords f hf hub
  have side {v} (contact : c.OnPath T (P.edgePath f v))
      (part : ∃ a b, Piece (h ∘ P.edgePath f) r v a b ∧ z ∈ Icc a b) :
      (v = x ∧ z ∈ Icc i j) ∨ (v = y ∧ z ∈ Icc l d) := by
    obtain ⟨m, n, piece, mem⟩ := part
    rcases contact with first | second
    · have eq := P.injective f ((code.first.unique _).mp ⟨on v, first⟩)
      subst v
      obtain ⟨rfl, rfl⟩ := piece.unique pair.first
      exact .inl ⟨rfl, mem⟩
    · have eq := P.injective f ((code.second.unique _).mp ⟨on v, second⟩)
      subst v
      obtain ⟨rfl, rfl⟩ := piece.unique pair.second
      exact .inr ⟨rfl, mem⟩
  have disjoint (a : z ∈ Icc i j) (b : z ∈ Icc l d) : False :=
    pair.gap.elim (fun g => g.lt.not_ge (b.1.trans a.2)) (fun g => g.lt.not_ge (a.1.trans b.2))
  rcases side first left with ⟨eq, mem⟩ | ⟨eq, mem⟩ <;>
    rcases side second right with ⟨eq', mem'⟩ | ⟨eq', mem'⟩
  · exact eq.trans eq'.symm
  · exact (disjoint mem mem').elim
  · exact (disjoint mem' mem).elim
  · exact eq.trans eq'.symm

theorem BandCut.port_contact_unique (B : BandCut P c h r) (exactArcs : ExactArcs T)
    (hf : c.Residual f) (hz : h (P.edgePath f z) = r) :
    ∃! t, BandFiber P c h r f z t := by
  obtain ⟨t, a, b, path, part, inside⟩ := B.cover hf hz.le
  exact ⟨t, ⟨hf, hz, path, a, b, part, inside⟩, fun _ other =>
    B.same_contact exactArcs hf other.contact path other.piece ⟨a, b, part, inside⟩⟩

inductive BandLabel (G : SimpleGraphFin) where
  | terminal (v : Fin G.numVerts)
  | before (arm : Fin G.numEdges)
  | after (arm : Fin G.numEdges)
  deriving DecidableEq

def BandHit (P : ParameterizedEdges T) (c : Cut G) (f : Fin G.numEdges)
    (t : I) (e : Fin G.numEdges) : Prop :=
  (e = c.e1 ∨ e = c.e2) ∧ ∃ hc : G.mustCross f e = true, t = P.crossingParameter f e hc

def BandMark (P : ParameterizedEdges T) (c : Cut G) (h : S.Point → ℝ)
    (r : ℝ) (f : Fin G.numEdges) (z t : I) : BandLabel G → Prop
  | .terminal v => (v = c.u ∨ v = c.v1 ∨ v = c.v2) ∧ Incident G f v ∧
      t = terminalTime G v f ∧ BandExitAt P h r v f z
  | .before e => BandHit P c f t e ∧ z < t ∧
      ∃ b, Piece (h ∘ P.edgePath f) r t z b
  | .after e => BandHit P c f t e ∧ t < z ∧
      ∃ a, Piece (h ∘ P.edgePath f) r t a z

theorem BandHit.arm_eq {g : Fin G.numEdges} (i : BandHit P c f t e)
    (j : BandHit P c f t g) : e = g := by
  obtain ⟨_, hc, first⟩ := i
  obtain ⟨_, hd, second⟩ := j
  exact P.crossingParameter_injective f e g hc hd (first.symm.trans second)

theorem BandHit.not_terminal (i : BandHit P c f t e) (v : Fin G.numVerts) :
    t ≠ terminalTime G v f := by
  obtain ⟨_, hc, rfl⟩ := i
  intro eq
  exact (terminalTime_end G v f).elim
    (fun ht => P.crossingParameter_ne_zero f e hc (eq.trans ht))
    (fun ht => P.crossingParameter_ne_one f e hc (eq.trans ht))

theorem BandMark.unique {k m : BandLabel G} (u : BandMark P c h r f z t k)
    (v : BandMark P c h r f z t m) : k = m := by
  cases k <;> cases m <;> simp only [BandMark] at u v
  · have left := (congrArg (P.edgePath f) u.2.2.1).trans (terminal_pos P u.2.1)
    have right := (congrArg (P.edgePath f) v.2.2.1).trans (terminal_pos P v.2.1)
    exact congrArg BandLabel.terminal (T.vertexPos_inj _ _ (left.symm.trans right))
  · exact (v.1.not_terminal _ u.2.2.1).elim
  · exact (v.1.not_terminal _ u.2.2.1).elim
  · exact (u.1.not_terminal _ v.2.2.1).elim
  · exact congrArg BandLabel.before (u.1.arm_eq v.1)
  · exact (u.2.1.not_gt v.2.1).elim
  · exact (u.1.not_terminal _ v.2.2.1).elim
  · exact (u.2.1.not_gt v.2.1).elim
  · exact congrArg BandLabel.after (u.1.arm_eq v.1)

theorem BandFiber.classify (F : BandFiber P c h r f z t) (exactArcs : ExactArcs T) :
    ∃! k : BandLabel G, BandMark P c h r f z t k := by
  refine existsUnique_of_exists_of_unique ?_ (fun _ _ => BandMark.unique)
  obtain ⟨a, b, piece, mem⟩ := F.piece
  have on := (range_iff P exactArcs f _).mp ⟨t, rfl⟩
  obtain ⟨arm, isArm, ne, meet⟩ : ∃ e, (e = c.e1 ∨ e = c.e2) ∧ f ≠ e ∧
      OnEdge T e (P.edgePath f t) := by
    rcases F.contact with first | second
    · exact ⟨_, .inl rfl, F.residual.1, first⟩
    · exact ⟨_, .inr rfl, F.residual.2, second⟩
  rcases meeting_cases ne on meet with ⟨v, incident, eq⟩ | ⟨hc, cross⟩
  · have time := P.injective f (eq.trans (terminal_pos P incident).symm)
    have path := (c.vertex_on_path T v).mp (eq ▸ F.contact)
    exact ⟨.terminal v, path, incident, time, a, b, time ▸ piece, mem, F.level⟩
  have time := P.crossing_parameter_unique f arm hc t _ cross (P.crossingParameter_spec f arm hc)
  have atArm : BandHit P c f t arm := ⟨isArm, hc, time⟩
  rcases (piece.ports z mem).mp F.level with ⟨rfl, left⟩ | ⟨rfl, right⟩
  · exact ⟨.before arm, atArm, (piece.incoming left).2.1, b, piece⟩
  · exact ⟨.after arm, atArm, (piece.outgoing right).1, a, piece⟩

theorem PlanarDrawing.DirectBand.port_fiber {D : PlanarDrawing P} (B : D.DirectBand c r)
    (exactArcs : ExactArcs T) (hp : D.band c p = r) (on : ∃ f, OnEdge T f p) :
    (∃! w : Fin G.numEdges × I, P.edgePath w.1 w.2 = p) ∧
    ∀ f z, P.edgePath f z = p → c.Residual f ∧
      (∃! t, BandFiber P c (D.band c) r f z t) ∧
      ∀ t, BandFiber P c (D.band c) r f z t →
        ∃! k, BandMark P c (D.band c) r f z t k := by
  refine ⟨B.adapted.owner_unique exactArcs hp on, ?_⟩
  intro f z eq
  have hf := B.adapted.port_residual hp ((range_iff P exactArcs f p).mp ⟨z,eq⟩)
  exact ⟨hf, B.adapted.toBandCut.port_contact_unique exactArcs hf (eq.symm ▸ hp),
    fun _ F => F.classify exactArcs⟩

namespace BandFiber

variable {g : Fin G.numEdges} {w u : I}

/-- The actual closed subarc from the contact to its port in either direction. -/
def branch (_ : BandFiber P c h r f z t) : Set S.Point :=
  P.edgePath f '' uIcc t z

theorem branch_piece (F : BandFiber P c h r f z t) {i : I} (hi : i ∈ uIcc t z) :
    ∃ a b, Piece (h ∘ P.edgePath f) r t a b ∧ i ∈ Icc a b := by
  obtain ⟨a, b, part, mem⟩ := F.piece
  exact ⟨a, b, part, uIcc_subset_Icc ⟨part.before, part.after⟩ mem hi⟩

theorem branch_low (F : BandFiber P c h r f z t) (hp : p ∈ F.branch) : h p ≤ r := by
  obtain ⟨i, hi, rfl⟩ := hp
  obtain ⟨_, _, part, mem⟩ := F.branch_piece hi
  exact part.inside i mem

theorem spine_inter (F : BandFiber P c h r f z t) (B : BandCut P c h r)
    (exactArcs : ExactArcs T) :
    F.branch ∩ {q | c.OnPath T q} = {P.edgePath f t} := by
  ext q
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, path⟩
    obtain ⟨a, b, piece⟩ := B.piece_at exactArcs F.residual path
    have eq := B.same_contact exactArcs F.residual path F.contact
      ⟨a, b, piece, piece.before, piece.after⟩ (F.branch_piece hi)
    exact congrArg (P.edgePath f) eq
  · rintro rfl
    exact ⟨⟨t, left_mem_uIcc, rfl⟩, F.contact⟩

/-- Distinct edges cannot cross inside the closed band. Any meeting
of their branches must therefore be an original vertex on the path. -/
theorem branch_vertex (F : BandFiber P c h r f z t) (H : BandFiber P c h r g w u)
    (B : BandCut P c h r) (exactArcs : ExactArcs T) (ne : f ≠ g)
    (hp : p ∈ F.branch ∩ H.branch) :
    ∃ v, (v = c.u ∨ v = c.v1 ∨ v = c.v2) ∧ Incident G f v ∧ Incident G g v ∧
      p = T.vertexPos v := by
  have low := F.branch_low hp.1
  have on {e : Fin G.numEdges} {j k : I} (J : BandFiber P c h r e j k)
      (mem : p ∈ J.branch) : OnEdge T e p := by
    obtain ⟨i, _, eq⟩ := mem
    exact (range_iff P exactArcs e _).mp ⟨i, eq⟩
  have hg := on H hp.2
  rcases meeting_cases ne (on F hp.1) hg with ⟨v, inc, eq⟩ | ⟨_, cross⟩
  · refine ⟨v, ?_, inc, (vertex_on_edge T _ v).mp (eq ▸ hg), eq⟩
    by_contra notOn
    exact low.not_gt (B.outside p (.inl ⟨v, fun h => notOn (.inl h),
      fun h => notOn (.inr (.inl h)), fun h => notOn (.inr (.inr h)), eq⟩))
  · exact (low.not_gt (B.outside p (.inr ⟨f, g, F.residual, H.residual, cross⟩))).elim

private theorem opposite_branches (F : BandFiber P c h r f z t)
    (H : BandFiber P c h r f w u) (B : BandCut P c h r) (exactArcs : ExactArcs T)
    (ne : P.edgePath f z ≠ P.edgePath f w) (hp : p ∈ F.branch ∩ H.branch) :
    p = P.edgePath f t ∧ p = P.edgePath f u := by
  obtain ⟨⟨i, hi, rfl⟩, j, hj, eq⟩ := hp
  obtain rfl := P.injective f eq
  obtain rfl := B.same_contact exactArcs F.residual F.contact H.contact
    (F.branch_piece hi) (H.branch_piece hj)
  obtain ⟨a, b, left, hz⟩ := F.piece
  obtain ⟨a', b', right, hw⟩ := H.piece
  obtain ⟨rfl, rfl⟩ := left.unique right
  have same : j = t := by
    rcases (left.ports z hz).mp F.level with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases (left.ports w hw).mp H.level with ⟨hw', _⟩ | ⟨hw', _⟩ <;> subst w
    · exact (ne rfl).elim
    · rw [uIcc_of_ge left.before] at hi
      rw [uIcc_of_le left.after] at hj
      exact le_antisymm hi.2 hj.1
    · rw [uIcc_of_le left.after] at hi
      rw [uIcc_of_ge left.before] at hj
      exact le_antisymm hj.2 hi.1
    · exact (ne rfl).elim
  exact ⟨congrArg _ same, congrArg _ same⟩

/-- Two different ports can meet only at a shared contact. On one
edge this may be the crossing between its two opposite branches. -/
theorem branch_inter (F : BandFiber P c h r f z t) (H : BandFiber P c h r g w u)
    (B : BandCut P c h r) (exactArcs : ExactArcs T)
    (ne : P.edgePath f z ≠ P.edgePath g w) (hp : p ∈ F.branch ∩ H.branch) :
    p = P.edgePath f t ∧ p = P.edgePath g u := by
  by_cases same : f = g
  · subst g
    exact F.opposite_branches H B exactArcs ne hp
  obtain ⟨v, on, _, _, eq⟩ := F.branch_vertex H B exactArcs same hp
  have path : c.OnPath T p := eq.symm ▸ ((c.vertex_on_path T v).mpr on)
  constructor
  · rw [← mem_singleton_iff, ← F.spine_inter B exactArcs]
    exact ⟨hp.1, path⟩
  · rw [← mem_singleton_iff, ← H.spine_inter B exactArcs]
    exact ⟨hp.2, path⟩

end BandFiber

end Db666.D2Geometry
