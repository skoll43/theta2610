import D2BandFibers
import D2Walk

/-!
# Tripods of actual band ports

Each port carries its contact time on the residual edge and the matching
time on the spine. For three ordered contacts, the middle one is the
common initial point of the paths to the three ports.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {r : ℝ}

structure BandPortAt (D : PlanarDrawing P) (c : Cut G) (r : ℝ) where
  f : Fin G.numEdges
  t : I
  z : I
  i : I
  fiber : BandFiber P c (D.band c) r f z t
  hit : D.spine c i = D.path f t

namespace BandPortAt

variable {D : PlanarDrawing P} (x : BandPortAt D c r)

def point : Plane := D.path x.f x.z

theorem level : tubeHeight (range (D.spine c)) x.point = r := by
  have level := x.fiber.level
  rw [PlanarDrawing.band, Function.comp_apply, D.realize] at level
  exact level

theorem contact_ne : x.t ≠ x.z := by
  obtain ⟨a,b,piece,mem⟩ := x.fiber.piece
  rcases (piece.ports x.z mem).mp x.fiber.level with ⟨eq, pos⟩ | ⟨eq, lt⟩
  · exact fun same => (piece.incoming pos).2.1.ne' (same.trans eq)
  · exact fun same => (piece.outgoing lt).1.ne (same.trans eq)

noncomputable def arm (m : I) : I → Plane :=
  walk (D.spine c) m x.i (D.path x.f) x.t x.z

theorem arm_start (m : I) : x.arm m 0 = D.spine c m := walk_start x.hit

theorem arm_end (m : I) : x.arm m 1 = x.point := walk_end ..

theorem arm_continuous (m : I) : Continuous (x.arm m) := by
  have path : Continuous (D.path x.f) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
      ((D.ψ.continuous.comp (P.edgePath x.f).continuous).congr (D.realize x.f))
  exact walk_continuous (D.spine_continuous c) path x.hit

theorem arm_toward {m : I} {d : Plane}
    (h₁ : m = x.i → StartsToward (D.path x.f) x.t x.z d)
    (h₂ : m ≠ x.i → StartsToward (D.spine c) m x.i d) :
    StartsToward (x.arm m) 0 1 d :=
  walk_toward x.contact_ne h₁ h₂

theorem arm_range (m : I) :
    range (x.arm m) ⊆ D.spine c '' uIcc m x.i ∪ D.path x.f '' uIcc x.t x.z :=
  walk_range ..

theorem arm_inside (B : D.DirectBand c r) (m a : I) :
    tubeHeight (range (D.spine c)) (x.arm m a) ≤ r := by
  rcases x.arm_range m (mem_range_self a) with ⟨i, _, eq⟩ | ⟨v, hv, eq⟩
  · rw [← eq, tubeHeight_coe, Metric.infDist_zero_of_mem (mem_range_self i)]
    exact (min_le_right _ _).trans B.adapted.width.1.le
  · have low := x.fiber.branch_low (p := P.edgePath x.f v) ⟨v, hv, rfl⟩
    rw [PlanarDrawing.band, Function.comp_apply, D.realize, eq] at low
    exact low

section Single

variable (B : D.DirectBand c r) (exactArcs : ExactArcs T)

include B exactArcs

theorem spine_meet {u v : I} (hv : v ∈ uIcc x.t x.z)
    (eq : D.spine c u = D.path x.f v) : u = x.i ∧ v = x.t := by
  have path := (D.on_spine exactArcs c x.f v).mp ⟨u, eq⟩
  have mem : P.edgePath x.f v ∈ x.fiber.branch ∩ {q | c.OnPath T q} :=
    ⟨⟨v, hv, rfl⟩, path⟩
  rw [x.fiber.spine_inter B.adapted.toBandCut exactArcs, mem_singleton_iff] at mem
  have vt := P.injective x.f mem
  rw [vt] at eq
  exact ⟨D.spine_injective exactArcs c (eq.trans x.hit.symm), vt⟩

theorem arm_root {m a : I} (eq : x.arm m a = D.spine c m) : a = 0 :=
  walk_root (D.spine_injective exactArcs c) (fun _ _ e => P.injective x.f (D.path_eq.mp e))
    x.contact_ne x.hit (fun _ _ _ hv e => x.spine_meet B exactArcs hv e) eq

theorem arm_spine {m u : I} (mem : D.spine c u ∈ range (x.arm m)) :
    u ∈ uIcc m x.i := by
  rcases x.arm_range m mem with ⟨i, hi, eq⟩ | ⟨v, hv, eq⟩
  · exact D.spine_injective exactArcs c eq ▸ hi
  · rw [(x.spine_meet B exactArcs hv eq.symm).1]
    exact right_mem_uIcc

end Single

variable (y z : BandPortAt D c r)

/-- The two residual parts of the walks can only meet on the spine. -/
theorem meet_on_spine (B : D.DirectBand c r) (exactArcs : ExactArcs T)
    (ne : x.point ≠ y.point) {m : I} {p : Plane}
    (hx : p ∈ range (x.arm m)) (hy : p ∈ range (y.arm m)) :
    p ∈ range (D.spine c) := by
  rcases x.arm_range m hx with ⟨j, _, eq⟩ | ⟨v, hv, ev⟩
  · exact ⟨j, eq⟩
  rcases y.arm_range m hy with ⟨j, _, eq⟩ | ⟨w, hw, ew⟩
  · exact ⟨j, eq⟩
  have eq := D.path_eq.mp (ev.trans ew.symm)
  have diff : P.edgePath x.f x.z ≠ P.edgePath y.f y.z := fun h => ne (D.path_eq.mpr h)
  have mem : P.edgePath x.f v ∈ x.fiber.branch ∩ y.fiber.branch :=
    ⟨⟨v, hv, rfl⟩, ⟨w, hw, eq.symm⟩⟩
  have atContact := (x.fiber.branch_inter y.fiber B.adapted.toBandCut exactArcs diff mem).1
  exact ⟨x.i, x.hit.trans ((D.path_eq.mpr atContact).symm.trans ev)⟩

theorem fork (B : D.DirectBand c r) (exactArcs : ExactArcs T)
    {m : I} (left : x.i ≤ m) (right : m ≤ y.i) (ne : x.point ≠ y.point) :
    Fork (x.arm m) (y.arm m) := by
  refine ⟨(x.arm_start m).trans (y.arm_start m).symm, ?_⟩
  intro a b eq
  obtain ⟨u, hu⟩ := x.meet_on_spine y B exactArcs ne (m := m)
    (mem_range_self a) ⟨b, eq.symm⟩
  have lo := x.arm_spine B exactArcs (m := m) ⟨a, hu.symm⟩
  have hi := y.arm_spine B exactArcs (m := m) ⟨b, (hu.trans eq).symm⟩
  rw [uIcc_of_ge left] at lo
  rw [uIcc_of_le right] at hi
  have um : u = m := le_antisymm lo.2 hi.1
  subst u
  exact ⟨x.arm_root B exactArcs hu.symm, y.arm_root B exactArcs (hu.trans eq).symm⟩

/-- The inequalities may be equalities, including a triple of exits at
one vertex. In this case the corresponding spine legs are omitted. -/
theorem tripod (B : D.DirectBand c r) (exactArcs : ExactArcs T)
    (xy : x.i ≤ y.i) (yz : y.i ≤ z.i)
    (nxy : x.point ≠ y.point) (nyz : y.point ≠ z.point) (nzx : z.point ≠ x.point) :
    Tripod (x.arm y.i) (y.arm y.i) (z.arm y.i) := by
  have xz := x.fork z B exactArcs xy yz nzx.symm
  exact ⟨x.arm_continuous _, y.arm_continuous _, z.arm_continuous _,
    x.fork y B exactArcs xy le_rfl nxy, y.fork z B exactArcs le_rfl yz nyz,
    xz.1.symm, fun a b eq => (xz.2 b a eq.symm).symm⟩

theorem point_injective (B : D.DirectBand c r) (exactArcs : ExactArcs T) :
    Function.Injective (point (D := D) (c := c) (r := r)) := by
  rintro ⟨f, t, a, i, F, fi⟩ ⟨g, u, b, j, H, gj⟩ eq
  have same := D.path_eq.mp (show D.path f a = D.path g b from eq)
  have edges := B.adapted.port_edge_eq F.level
    ((range_iff P exactArcs f _).mp ⟨a, rfl⟩) ((range_iff P exactArcs g _).mp ⟨b, same.symm⟩)
  subst g
  obtain rfl := P.injective f same
  obtain rfl := (B.adapted.toBandCut.port_contact_unique exactArcs F.residual F.level).unique F H
  obtain rfl := D.spine_injective exactArcs c (fi.trans gj.symm)
  rfl

end BandPortAt

theorem PlanarDrawing.DirectBand.port_at {D : PlanarDrawing P} (B : D.DirectBand c r)
    (exactArcs : ExactArcs T) {p : S.Point} (hp : D.band c p = r)
    (on : ∃ f, OnEdge T f p) :
    ∃! x : BandPortAt D c r, D.ψ p = (x.point : Sphere) := by
  obtain ⟨owner, fibers⟩ := B.port_fiber exactArcs hp on
  obtain ⟨⟨f, a⟩, eq, _⟩ := owner
  obtain ⟨t, F, _⟩ := (fibers f a eq).2.1
  obtain ⟨i, hit⟩ := (D.on_spine exactArcs c f t).mpr F.contact
  let x : BandPortAt D c r := ⟨f, t, a, i, F, hit⟩
  have hx : D.ψ p = (x.point : Sphere) := (congrArg D.ψ eq.symm).trans (D.realize f a)
  exact ⟨x, hx, fun _ hy => BandPortAt.point_injective B exactArcs
    (OnePoint.coe_injective (hy.symm.trans hx))⟩

/-- For a fixed residual edge a label determines the actual port time. -/
theorem BandMark.port_eq {h : S.Point → ℝ} {f : Fin G.numEdges} {a b t u : I}
    {k : BandLabel G} (x : BandMark P c h r f a t k) (y : BandMark P c h r f b u k)
    (B : BandCut P c h r) (exactArcs : ExactArcs T) (hf : c.Residual f) : a = b := by
  cases k with
  | terminal v =>
    obtain ⟨path, inc, _, hx⟩ := x
    exact (B.terminal_port_unique exactArcs ((c.vertex_on_path T v).mpr path) hf inc).unique
      hx y.2.2.2
  | before e =>
    obtain ⟨⟨_, hc, rfl⟩, _, d, left⟩ := x
    obtain ⟨⟨_, _, rfl⟩, _, d', right⟩ := y
    exact (left.unique right).1
  | after e =>
    obtain ⟨⟨_, hc, rfl⟩, _, d, left⟩ := x
    obtain ⟨⟨_, _, rfl⟩, _, d', right⟩ := y
    exact (left.unique right).2

namespace PlanarDrawing.DirectBand

variable {D : PlanarDrawing P}

theorem finite_ports (B : D.DirectBand c r) (exactArcs : ExactArcs T) :
    Finite (BandPortAt D c r) := by
  let decode : Fin G.numVerts ⊕ Fin G.numEdges ⊕ Fin G.numEdges → BandLabel G
    | .inl v => .terminal v
    | .inr (.inl e) => .before e
    | .inr (.inr e) => .after e
  let _ : Finite (BandLabel G) := Finite.of_surjective decode (by
    rintro (v | e | e)
    · exact ⟨.inl v, rfl⟩
    · exact ⟨.inr (.inl e), rfl⟩
    · exact ⟨.inr (.inr e), rfl⟩)
  choose label mark using fun x : BandPortAt D c r => (x.fiber.classify exactArcs).exists
  apply Finite.of_injective (fun x : BandPortAt D c r => (x.f, label x))
  intro x y eq
  obtain ⟨ef, ek⟩ := Prod.mk.inj eq
  have same := mark x
  rw [ef, ek] at same
  have ez := same.port_eq (mark y) B.adapted.toBandCut exactArcs y.fiber.residual
  apply BandPortAt.point_injective B exactArcs
  rw [BandPortAt.point, BandPortAt.point, ef, ez]

theorem port_iff (B : D.DirectBand c r) (exactArcs : ExactArcs T) (p : S.Point) :
    (D.band c p = r ∧ ∃ f, OnEdge T f p) ↔
      ∃ x : BandPortAt D c r, D.ψ p = (x.point : Sphere) := by
  constructor
  · rintro ⟨level, on⟩
    exact (B.port_at exactArcs level on).exists
  · rintro ⟨x, eq⟩
    have pos := D.ψ.injective ((D.realize x.f x.z).trans eq.symm)
    exact ⟨pos ▸ x.fiber.level, x.f, (range_iff P exactArcs x.f p).mp ⟨x.z, pos⟩⟩

end PlanarDrawing.DirectBand

end Db666.D2Geometry
