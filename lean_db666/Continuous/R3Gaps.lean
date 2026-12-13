import R3Base
import KContact
import D2CrossingArms

/-!
# Isolating the three sides of a free crossing triple

The comparisons in `Adj` detect consecutive crossing parameters in either
order. In an exact plane family there are no visits from another edge to
the open interval. A fourth edge also misses both endpoints.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open D2Plane D2Geometry ContinuousCrossingOrder Theta2610Encoder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {sg : Edge → Edge → Bool} {hs : ∀ e x, Cross e x → sg e x = !(sg x e)}
variable (A : PlaneFamily P)

noncomputable def side (A : PlaneFamily P) (e x y : Edge) (hx : Cross e x) (hy : Cross e y) :
    Set Plane :=
  A.path e '' uIcc (P.crossingParameter e x hx) (P.crossingParameter e y hy)

noncomputable def openSide (A : PlaneFamily P) (e x y : Edge) (hx : Cross e x) (hy : Cross e y) :
    Set Plane :=
  A.path e '' Ioo (min (P.crossingParameter e x hx) (P.crossingParameter e y hy))
    (max (P.crossingParameter e x hx) (P.crossingParameter e y hy))

private theorem strict_between {a b z : I} :
    z ∈ Ioo (min a b) (max a b) ↔ (a < z ∧ z < b) ∨ (b < z ∧ z < a) := by
  rw [mem_Ioo, min_lt_iff, lt_max_iff]
  grind

private theorem test_iff {e x y f : Edge} (hx : Cross e x) (hy : Cross e y)
    (hf : Cross e f) (fx : f ≠ x) (fy : f ≠ y) :
    (P.toCrossingPattern sg hs).crossOrder e x f = (P.toCrossingPattern sg hs).crossOrder e y f ↔
    P.crossingParameter e f hf ∉
      Ioo (min (P.crossingParameter e x hx) (P.crossingParameter e y hy))
        (max (P.crossingParameter e x hx) (P.crossingParameter e y hy)) := by
  erw [Bool.eq_iff_iff, P.crossOrder_eq_time sg hs e x f, P.crossOrder_eq_time sg hs e y f,
    P.crossingTime_eq_parameter e x hx, P.crossingTime_eq_parameter e y hy,
    P.crossingTime_eq_parameter e f hf, strict_between]
  have ne₁ := mt (P.crossingParameter_injective e f x hf hx) fx
  have ne₂ := mt (P.crossingParameter_injective e f y hf hy) fy
  change (P.crossingParameter e x hx < P.crossingParameter e f hf ↔
    P.crossingParameter e y hy < P.crossingParameter e f hf) ↔ _
  grind

theorem adj_iff_consecutive {e x y : Edge} (hx : Cross e x) (hy : Cross e y)
    (xy : x ≠ y) :
    Adj (P.toCrossingPattern sg hs) e x y ↔
      Consecutive (A.mesh e)
        (min (P.crossingParameter e x hx) (P.crossingParameter e y hy))
        (max (P.crossingParameter e x hx) (P.crossingParameter e y hy)) := by
  constructor
  · intro adj
    have hx' := A.crossing_mem hx
    have hy' := A.crossing_mem hy
    refine ⟨?_, ?_, min_lt_max.mpr (mt (P.crossingParameter_injective e x y hx hy) xy), ?_⟩
    · rw [min_def]
      split <;> assumption
    · rw [max_def]
      split <;> assumption
    intro z mem inside
    rcases A.mem_mesh.mp mem with rfl | rfl | ⟨f, hf, rfl⟩
    · exact inside.1.not_ge unitInterval.nonneg'
    · exact inside.2.not_ge unitInterval.le_one'
    have between := strict_between.mp inside
    have fx : f ≠ x := by
      rintro rfl
      exact between.elim (fun h => h.1.false) (fun h => h.2.false)
    have fy : f ≠ y := by
      rintro rfl
      exact between.elim (fun h => h.2.false) (fun h => h.1.false)
    exact (test_iff hx hy hf fx fy).mp (adj f hf fx fy) inside
  · intro gap f hf fx fy
    exact (test_iff hx hy hf fx fy).mpr (gap.2.2.2 _ (A.crossing_mem hf))

theorem openSide_disjoint (ex : ExactArcs T) {e x y f : Edge} (hx : Cross e x)
    (hy : Cross e y) (xy : x ≠ y) (adj : Adj (P.toCrossingPattern sg hs) e x y)
    (fe : f ≠ e) : Disjoint (openSide A e x y hx hy) (range (A.path f)) := by
  have gap := (adj_iff_consecutive A hx hy xy).mp adj
  rw [disjoint_left]
  rintro _ ⟨t, inside, rfl⟩ ⟨z, eq⟩
  exact gap.2.2.2 t (A.meet_mem ex fe.symm eq.symm) inside

theorem side_disjoint (ex : ExactArcs T) {e x y f : Edge} (hx : Cross e x)
    (hy : Cross e y) (xy : x ≠ y) (adj : Adj (P.toCrossingPattern sg hs) e x y)
    (fe : f ≠ e) (fx : f ≠ x) (fy : f ≠ y) :
    Disjoint (side A e x y hx hy) (range (A.path f)) := by
  rw [disjoint_left]
  rintro _ ⟨t, mem, rfl⟩ ⟨z, eq⟩
  have tx : t ≠ P.crossingParameter e x hx := by
    rintro rfl
    exact (A.crossing_visits ex hx eq).elim (fun h => fe h.1) (fun h => fx h.1)
  have ty : t ≠ P.crossingParameter e y hy := by
    rintro rfl
    exact (A.crossing_visits ex hy eq).elim (fun h => fe h.1) (fun h => fy h.1)
  apply disjoint_left.mp (openSide_disjoint A ex hx hy xy adj fe) _ ⟨z, eq⟩
  refine ⟨t, strict_between.mpr ?_, rfl⟩
  rcases mem_uIcc.mp mem with a | a
  · exact .inl ⟨a.1.lt_of_ne tx.symm, a.2.lt_of_ne ty⟩
  · exact .inr ⟨a.1.lt_of_ne ty.symm, a.2.lt_of_ne tx⟩

/-- Geometric conditions on a single side, independent of any sign assignment. -/
structure SideGap (A : PlaneFamily P) (e x y : Edge) (hx : Cross e x) (hy : Cross e y) :
    Prop where
  consecutive : Consecutive (A.mesh e)
    (min (P.crossingParameter e x hx) (P.crossingParameter e y hy))
    (max (P.crossingParameter e x hx) (P.crossingParameter e y hy))
  interior : ∀ f, f ≠ e → Disjoint (openSide A e x y hx hy) (range (A.path f))
  closed : ∀ f, f ≠ e → f ≠ x → f ≠ y → Disjoint (side A e x y hx hy) (range (A.path f))

theorem adj_iff_gap (ex : ExactArcs T) {e x y : Edge} (hx : Cross e x) (hy : Cross e y)
    (xy : x ≠ y) : Adj (P.toCrossingPattern sg hs) e x y ↔ SideGap A e x y hx hy :=
  ⟨fun adj =>
    ⟨(adj_iff_consecutive A hx hy xy).mp adj,
      fun _ => openSide_disjoint A ex hx hy xy adj, fun _ => side_disjoint A ex hx hy xy adj⟩,
    fun gap => (adj_iff_consecutive A hx hy xy).mpr gap.consecutive⟩

/-- All three closed subarcs are free of visits by any fourth edge. -/
theorem free_iff_gaps (ex : ExactArcs T) {t : Triple} (ok : t.Valid) :
    Free (P.toCrossingPattern sg hs) t ↔
      SideGap A t.a t.b t.c ok.2.2.1 ok.2.2.2.1 ∧
      SideGap A t.b t.a t.c ((theta2610SimpleGraph.mustCross_symm t.b t.a).trans ok.2.2.1)
        ok.2.2.2.2 ∧
      SideGap A t.c t.a t.b ((theta2610SimpleGraph.mustCross_symm t.c t.a).trans ok.2.2.2.1)
        ((theta2610SimpleGraph.mustCross_symm t.c t.b).trans ok.2.2.2.2) := by
  obtain ⟨ab, bc, hab, hac, hbc⟩ := ok
  exact and_congr (adj_iff_gap A ex hab hac bc.ne)
    (and_congr
      (adj_iff_gap A ex ((theta2610SimpleGraph.mustCross_symm t.b t.a).trans hab) hbc
        (ab.trans bc).ne)
      (adj_iff_gap A ex ((theta2610SimpleGraph.mustCross_symm t.c t.a).trans hac)
        ((theta2610SimpleGraph.mustCross_symm t.c t.b).trans hbc) ab.ne))

end Db666.R3
