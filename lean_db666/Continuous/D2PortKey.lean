import D2SpineChords

/-!
Clockwise order along the boundary of a thickened spine. The upper bank
runs in increasing path time and the lower bank in decreasing time.
Contacts with the same time on the same bank use a local clockwise rank.
-/

open scoped unitInterval

namespace Db666.D2Geometry

structure PortKey where
  time : I
  upper : Bool
  rank : ℕ

namespace PortKey

def lt (x y : PortKey) : Prop :=
  (x.upper = true ∧ y.upper = false) ∨
  (x.upper = y.upper ∧ ((if x.upper then x.time < y.time else y.time < x.time) ∨
    (x.time = y.time ∧ x.rank < y.rank)))

def cw (x y z : PortKey) : Prop :=
  (x.lt y ∧ y.lt z) ∨ (y.lt z ∧ z.lt x) ∨ (z.lt x ∧ x.lt y)

noncomputable def slot (x : PortKey) : Fin 8 :=
  if x.time = 0 then 7
  else if x.time = 1 then 3
  else if x.upper then
    if x.time < hubTime then 0 else if x.time = hubTime then 1 else 2
  else
    if x.time < hubTime then 6 else if x.time = hubTime then 5 else 4

def Valid (x : PortKey) : Prop :=
  (x.time = 0 → x.upper = false) ∧ (x.time = 1 → x.upper = true)

variable {x y z : PortKey}

theorem lt_asymm (h : x.lt y) : ¬ y.lt x := by
  unfold lt at *
  grind

theorem lt_trans (h : x.lt y) (k : y.lt z) : x.lt z := by
  unfold lt at *
  grind

theorem lt_trichotomy (x y : PortKey) : x.lt y ∨ x = y ∨ y.lt x := by
  cases x
  cases y
  simp only [lt, PortKey.mk.injEq]
  grind

theorem cw_rotate (h : x.cw y z) : y.cw z x := by
  rcases h with h | h | h
  · exact .inr (.inr h)
  · exact .inl h
  · exact .inr (.inl h)

theorem cw_asymm (h : x.cw y z) : ¬ x.cw z y := by
  have a : ¬ (x.lt y ∧ y.lt x) := fun u => lt_asymm u.1 u.2
  have b : ¬ (y.lt z ∧ z.lt y) := fun u => lt_asymm u.1 u.2
  have c : ¬ (z.lt x ∧ x.lt z) := fun u => lt_asymm u.1 u.2
  unfold cw at *
  grind

theorem lt_of_times (h : x.time < y.time) : x.lt y ↔ x.upper = true := by
  cases a : x.upper <;> cases b : y.upper <;> simp [lt, a, b, h, h.ne, h.not_gt]

theorem lt_of_times_rev (h : y.time < x.time) : x.lt y ↔ y.upper = false := by
  cases a : x.upper <;> cases b : y.upper <;> simp [lt, a, b, h, h.ne', h.not_gt]

theorem lt_of_time_eq (h : x.time = y.time) :
    x.lt y ↔ (x.upper = true ∧ y.upper = false) ∨
      (x.upper = y.upper ∧ x.rank < y.rank) := by
  simp [lt, h]

/-- At distinct times only the middle bank decides the orientation. -/
theorem cw_strict (hxy : x.time < y.time) (hyz : y.time < z.time) :
    x.cw y z ↔ y.upper = true := by
  rw [cw, lt_of_times hxy, lt_of_times hyz, lt_of_times_rev (hxy.trans hyz)]
  cases x.upper <;> simp

theorem cw_first_tie (hxy : x.time = y.time) (hyz : y.time < z.time) :
    x.cw y z ↔ (x.upper = false ∧ y.upper = true) ∨
      (x.upper = y.upper ∧ x.rank < y.rank) := by
  rw [cw, lt_of_time_eq hxy, lt_of_times hyz, lt_of_times_rev (hxy.trans_lt hyz)]
  cases x.upper <;> cases y.upper <;> simp

theorem cw_second_tie (hxy : x.time < y.time) (hyz : y.time = z.time) :
    x.cw y z ↔ (y.upper = true ∧ z.upper = false) ∨
      (y.upper = z.upper ∧ y.rank < z.rank) := by
  rw [cw, lt_of_times hxy, lt_of_time_eq hyz, lt_of_times_rev (hxy.trans_eq hyz)]
  cases x.upper <;> simp

theorem upper_iff_slot (hx : x.Valid) : x.upper = true ↔ x.slot < 4 := by
  unfold Valid at hx
  unfold slot
  grind

theorem slot_mono (hx : x.Valid) (hy : y.Valid) (h : x.lt y) : x.slot ≤ y.slot := by
  rcases h with ⟨u, v⟩ | ⟨same, time⟩
  · have lo := (upper_iff_slot hx).mp u
    have hi : ¬ y.slot < 4 := fun h => Bool.noConfusion (v.symm.trans ((upper_iff_slot hy).mpr h))
    exact lo.le.trans (le_of_not_gt hi)
  have xa : 0 ≤ x.time := unitInterval.nonneg'
  have ya : 0 ≤ y.time := unitInterval.nonneg'
  have xb : x.time ≤ 1 := unitInterval.le_one'
  have yb : y.time ≤ 1 := unitInterval.le_one'
  unfold Valid at hx hy
  unfold slot
  grind

theorem slot_lt (hx : x.Valid) (hy : y.Valid) (h : x.slot < y.slot) : x.lt y := by
  rcases lt_trichotomy x y with lt | rfl | gt
  · exact lt
  · exact False.elim (lt_irrefl _ h)
  · exact False.elim (h.not_ge (slot_mono hy hx gt))

/-- Reading the eight stretches in order is equivalent to the two-bank
comparison. Within a stretch, the rank is used only at equal times. -/
theorem lt_iff_slot (hx : x.Valid) (hy : y.Valid) :
    x.lt y ↔ x.slot < y.slot ∨ (x.slot = y.slot ∧
      ((if x.upper then x.time < y.time else y.time < x.time) ∨
        (x.time = y.time ∧ x.rank < y.rank))) := by
  have same (eq : x.slot = y.slot) : x.upper = y.upper :=
    Bool.eq_iff_iff.mpr (by rw [upper_iff_slot hx, upper_iff_slot hy, eq])
  constructor
  · intro h
    rcases (slot_mono hx hy h).eq_or_lt with eq | lt
    · refine .inr ⟨eq, ?_⟩
      have := same eq
      exact (h.resolve_left (by grind)).2
    · exact .inl lt
  · rintro (lt | ⟨eq, inside⟩)
    · exact slot_lt hx hy lt
    · exact .inr ⟨same eq, inside⟩

end PortKey
end Db666.D2Geometry
