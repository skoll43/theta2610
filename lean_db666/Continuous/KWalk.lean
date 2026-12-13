import KChart
import KPort
import KSeparate
import D2Walk

/-!
# K §2. Interior walks to the boundary ports

Start at the median contact along the cut edge. Each walk follows the
cut to its own contact and then follows the incident edge to its port.
The two ports of a single transversal belong to opposite subintervals
and are treated separately from ports on distinct incident edges.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S G} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Fin G.numEdges} {r : ℝ}

namespace KPortAt

variable (x : KPortAt D e r)

noncomputable def arm (m : I) : I → Plane :=
  walk (D.path e) m x.i (D.path x.f) x.t x.z

theorem arm_start (m : I) : x.arm m 0 = D.path e m := walk_start x.hit

theorem arm_end (m : I) : x.arm m 1 = x.point := walk_end ..

theorem arm_continuous (m : I) : Continuous (x.arm m) :=
  walk_continuous (D.path_continuous e) (D.path_continuous x.f) x.hit

theorem arm_toward {m : I} {d : Plane}
    (h₁ : m = x.i → StartsToward (D.path x.f) x.t x.z d)
    (h₂ : m ≠ x.i → StartsToward (D.path e) m x.i d) :
    StartsToward (x.arm m) 0 1 d :=
  walk_toward x.contact_ne h₁ h₂

theorem self_start {d : Plane} (ray : StartsToward (D.path x.f) x.t x.z d) :
    StartsToward (x.arm x.i) 0 1 d :=
  x.arm_toward (fun _ => ray) (fun ne => (ne rfl).elim)

theorem from_spine {d : Plane} {m : I} (ne : m ≠ x.i)
    (ray : StartsToward (D.path e) m x.i d) : StartsToward (x.arm m) 0 1 d :=
  x.arm_toward (fun h => (ne h).elim) (fun _ => ray)

theorem same_start {d : Plane} {m : I} (eq : m = x.i)
    (ray : StartsToward (D.path x.f) x.t x.z d) : StartsToward (x.arm m) 0 1 d :=
  eq.symm ▸ x.self_start ray

theorem arm_range (m : I) :
    range (x.arm m) ⊆ D.path e '' uIcc m x.i ∪ D.path x.f '' uIcc x.t x.z :=
  walk_range ..

theorem arm_inside (B : D.KPieces e r) (m a : I) :
    tubeHeight (range (D.path e)) (x.arm m a) ≤ r := by
  rcases x.arm_range m (mem_range_self a) with ⟨i, _, eq⟩ | ⟨v, hv, eq⟩
  · rw [← eq, tubeHeight_coe, Metric.infDist_zero_of_mem (mem_range_self i)]
    exact (min_le_right _ _).trans x.pos.le
  · rw [← eq]
    exact x.low B hv

theorem spine_meet (ex : ExactArcs T) {u v : I} (eq : D.path e u = D.path x.f v) :
    u = x.i ∧ v = x.t :=
  (D.kTime_eq_iff ex x.ne.symm u v).mp eq

theorem arm_root (ex : ExactArcs T) {m a : I} (eq : x.arm m a = D.path e m) : a = 0 :=
  walk_root (D.path_injective e) (D.path_injective x.f) x.contact_ne x.hit
    (fun _ _ _ _ eq => x.spine_meet ex eq) eq

theorem arm_spine (ex : ExactArcs T) {m u : I} (mem : D.path e u ∈ range (x.arm m)) :
    u ∈ uIcc m x.i := by
  rcases x.arm_range m mem with ⟨i, hi, eq⟩ | ⟨v, _, eq⟩
  · exact D.path_injective e eq ▸ hi
  · rw [(x.spine_meet ex eq.symm).1]
    exact right_mem_uIcc

variable (y z : KPortAt D e r)

private theorem same_terminal (edge : x.f = y.f)
    (eq : terminalTime G x.v x.f = terminalTime G y.v y.f) : x = y := by
  refine x.ext edge (T.vertexPos_inj _ _ ?_)
  rw [← terminal_pos P x.leg.inc, ← terminal_pos P y.leg.inc, eq, edge]

/-- Distinct exits of one residual edge meet only at its contact with the cut. -/
private theorem same_edge_meet (ex : ExactArcs T) (edge : x.f = y.f) (ne : x ≠ y)
    {v w : I} (hv : v ∈ uIcc x.t x.z) (hw : w ∈ uIcc y.t y.z)
    (eq : D.path x.f v = D.path y.f w) : v = x.t := by
  have same : x.t = y.t :=
    (D.kTime_iff ex y.ne _).mp ⟨x.i, by rw [x.hit, edge]⟩
  rw [edge] at eq
  obtain rfl := D.path_injective y.f eq
  rcases x.side with ⟨sx, left⟩ | ⟨sx, right⟩ <;>
    rcases y.side with ⟨sy, before⟩ | ⟨sy, after⟩
  · exact (ne (x.same_terminal y edge (sx.trans sy.symm))).elim
  · rw [uIcc_of_ge left.le] at hv
    rw [uIcc_of_le after.le] at hw
    exact le_antisymm hv.2 (same.trans_le hw.1)
  · rw [uIcc_of_le right.le] at hv
    rw [uIcc_of_ge before.le] at hw
    exact le_antisymm (hw.2.trans_eq same.symm) hv.1
  · exact (ne (x.same_terminal y edge (sx.trans sy.symm))).elim

theorem point_injective (sep : D.KSeparate e r) (ex : ExactArcs T) :
    Function.Injective (point (D := D) (e := e) (r := r)) := by
  intro x y eq
  have edge : x.f = y.f := by
    by_contra ne
    exact sep.boundary_ne x.pos ne x.leg.level y.z eq
  by_contra ne
  exact x.contact_ne (x.same_edge_meet y ex edge ne right_mem_uIcc right_mem_uIcc eq).symm

theorem meet_on_spine (B : D.KPieces e r) (sep : D.KSeparate e r) (ex : ExactArcs T)
    (ne : x.point ≠ y.point) {m : I} {p : Plane}
    (hx : p ∈ range (x.arm m)) (hy : p ∈ range (y.arm m)) :
    p ∈ range (D.path e) := by
  rcases x.arm_range m hx with ⟨j, _, eq⟩ | ⟨v, hv, ev⟩
  · exact ⟨j, eq⟩
  rcases y.arm_range m hy with ⟨j, _, eq⟩ | ⟨w, hw, ew⟩
  · exact ⟨j, eq⟩
  have eq := ev.trans ew.symm
  rw [← ev]
  by_cases edge : x.f = y.f
  · have diff : x ≠ y := fun h => ne (congrArg point h)
    rw [x.same_edge_meet y ex edge diff hv hw eq]
    exact ⟨x.i, x.hit⟩
  · exact sep x.f y.f edge v w eq (x.low B hv)

theorem fork (B : D.KPieces e r) (sep : D.KSeparate e r) (ex : ExactArcs T)
    {m : I} (left : x.i ≤ m) (right : m ≤ y.i) (ne : x.point ≠ y.point) :
    Fork (x.arm m) (y.arm m) := by
  refine ⟨(x.arm_start m).trans (y.arm_start m).symm, ?_⟩
  intro a b eq
  obtain ⟨u, hu⟩ := x.meet_on_spine y B sep ex ne (m := m) (mem_range_self a) ⟨b, eq.symm⟩
  have lo := x.arm_spine ex (m := m) ⟨a, hu.symm⟩
  have hi := y.arm_spine ex (m := m) ⟨b, (hu.trans eq).symm⟩
  rw [uIcc_of_ge left] at lo
  rw [uIcc_of_le right] at hi
  have um : u = m := le_antisymm lo.2 hi.1
  subst u
  exact ⟨x.arm_root ex hu.symm, y.arm_root ex (hu.trans eq).symm⟩

theorem tripod (B : D.KPieces e r) (sep : D.KSeparate e r) (ex : ExactArcs T)
    (a : x.i ≤ y.i) (b : y.i ≤ z.i)
    (xy : x.point ≠ y.point) (yz : y.point ≠ z.point) (zx : z.point ≠ x.point) :
    Tripod (x.arm y.i) (y.arm y.i) (z.arm y.i) := by
  have xz := x.fork z B sep ex a b zx.symm
  exact ⟨x.arm_continuous _, y.arm_continuous _, z.arm_continuous _,
    x.fork y B sep ex a le_rfl xy, y.fork z B sep ex le_rfl b yz,
    xz.1.symm, fun i j eq => (xz.2 j i eq.symm).symm⟩

end KPortAt

theorem KChart.median (A : KChart D e r) {x y z : KPortAt D e r} {p q w : Plane}
    (B : D.KPieces e r) (sep : D.KSeparate e r) (ex : ExactArcs T)
    (a : x.i ≤ y.i) (b : y.i ≤ z.i)
    (xy : x.point ≠ y.point) (yz : y.point ≠ z.point) (zx : z.point ≠ x.point)
    (df : StartsToward (x.arm y.i) 0 1 p) (dg : StartsToward (y.arm y.i) 0 1 q)
    (dh : StartsToward (z.arm y.i) 0 1 w) :
    A.cw x.point y.point z.point ↔ CycleCW p q w := by
  have order := A.tripod_cw (x.tripod y z B sep ex a b xy yz zx)
    (x.arm_inside B _) (y.arm_inside B _) (z.arm_inside B _)
    (by rw [x.arm_end]; exact x.level) (by rw [y.arm_end]; exact y.level)
    (by rw [z.arm_end]; exact z.level) df dg dh
  rwa [x.arm_end, y.arm_end, z.arm_end] at order

end Db666.D2Geometry
