import SphereEulerArray

/-!
# Reversing the rotation at every vertex

The array routine counts the least dart on each orbit. Reversing the
arrows and relabelling the darts preserves this count, even though
the least labels themselves may change. For vertices the relabelling
is the identity and for faces it is the twin involution.
-/

namespace Db666.D2Geometry

namespace SphereEuler

open Function

variable {m : ℕ} {s t : Fin m → Fin m} {x y z : Fin m}

def Reach (s : Fin m → Fin m) (x y : Fin m) : Prop :=
  ∃ k : ℕ, s^[k] x = y

def Least (s : Fin m → Fin m) (x : Fin m) : Prop :=
  ∀ y, Reach s x y → x ≤ y

theorem Reach.refl (x : Fin m) : Reach s x x := ⟨0, rfl⟩

theorem Reach.trans (a : Reach s x y) (b : Reach s y z) : Reach s x z := by
  obtain ⟨i, rfl⟩ := a
  obtain ⟨j, rfl⟩ := b
  exact ⟨j + i, iterate_add_apply ..⟩

private theorem returns (inj : Injective s) (x : Fin m) :
    ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ s^[p] x = x := by
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (m+1) => s^[i.val] x) (by simp)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨j.val - i.val, by omega, by omega, iterate_cancel inj eq.symm⟩
  · exact ⟨i.val - j.val, by omega, by omega, iterate_cancel inj eq⟩

/-- A shortest walk ends before the first positive return to its origin. -/
private theorem Reach.short (a : Reach s x y) (inj : Injective s) :
    ∃ p k : ℕ, s^[p] x = x ∧ k < p ∧ p ≤ m ∧ s^[k] x = y ∧
      ∀ i, 0 < i → i ≤ k → s^[i] x ≠ x := by
  obtain ⟨p, pos, bound, back⟩ := returns inj x
  let k := Nat.find a
  have eq : s^[k] x = y := Nat.find_spec a
  have no (i : ℕ) (hi : 0 < i) (le : i ≤ k) (ret : s^[i] x = x) : False := by
    apply Nat.find_min a (show k - i < k by omega)
    calc
      s^[k-i] x = s^[k-i] (s^[i] x) := congrArg (s^[k-i]) ret.symm
      _ = y := by rw [← iterate_add_apply, Nat.sub_add_cancel le, eq]
  exact ⟨p, k, back, lt_of_not_ge (fun le => no p pos le back), bound, eq, no⟩

theorem Reach.symm (a : Reach s x y) (inj : Injective s) : Reach s y x := by
  obtain ⟨p, k, back, lt, _, eq, _⟩ := a.short inj
  refine ⟨p-k, ?_⟩
  rw [← eq, ← iterate_add_apply, Nat.sub_add_cancel lt.le, back]

private theorem aux_le (a : Array ℕ) (start cur best fuel : ℕ) :
    orbitMinAux a start cur best fuel ≤ best := by
  induction fuel generalizing cur best with
  | zero => exact le_rfl
  | succ fuel ih =>
    rw [orbitMinAux]
    split
    · split <;> omega
    · refine (ih _ _).trans ?_
      split <;> omega

/-- Every dart reached before a return is inspected by the loop. -/
private theorem visit (s : Fin m → Fin m) (start cur : Fin m) (best fuel k : ℕ)
    (enough : k < fuel) (before : ∀ i < k, s^[i+1] cur ≠ start) :
    orbitMinAux (finToArr s) start.val cur.val best fuel ≤ (s^[k+1] cur).val := by
  induction k generalizing cur best fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [orbitMinAux, finToArr_getElem_bang s cur.val cur.isLt]
      have low : (if (s cur).val < best then (s cur).val else best) ≤ (s cur).val :=
        by split <;> omega
      split
      · exact low
      · exact (aux_le _ _ _ _ _).trans low
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have ne : (s cur).val ≠ start.val := fun eq => before 0 (by omega) (Fin.ext eq)
      rw [orbitMinAux, finToArr_getElem_bang s cur.val cur.isLt]
      simp only [beq_iff_eq, ne, ↓reduceIte, iterate_succ_apply s (k+1)]
      exact ih (s cur) _ fuel (by omega) (fun i hi => before (i+1) (by omega))

private theorem carry (cur : Reach s x y) (best : Reach s x z) (fuel : ℕ) :
    ∃ w, Reach s x w ∧ orbitMinAux (finToArr s) x.val y.val z.val fuel = w.val := by
  induction fuel generalizing y z with
  | zero => exact ⟨z, best, rfl⟩
  | succ fuel ih =>
    have next : Reach s x (s y) := cur.trans ⟨1, rfl⟩
    have step : ∃ w, Reach s x w ∧
        (if (s y).val < z.val then (s y).val else z.val) = w.val := by
      split
      · exact ⟨s y, next, rfl⟩
      · exact ⟨z, best, rfl⟩
    obtain ⟨w, hw, eq⟩ := step
    rw [orbitMinAux, finToArr_getElem_bang s y.val y.isLt]
    split
    · exact ⟨w, hw, eq⟩
    · exact eq.symm ▸ ih next hw

theorem orbitMinAux_le (inj : Injective s) (h : Reach s x y) :
    orbitMinAux (finToArr s) x.val x.val x.val m ≤ y.val := by
  obtain ⟨p, k, _, lt, size, rfl, no⟩ := h.short inj
  cases k with
  | zero => exact aux_le ..
  | succ k =>
    exact visit s x x x.val m k (by omega) (fun i hi => no (i+1) (by omega) (by omega))

/-- The executable traversal really returns the least member of the orbit. -/
theorem orbitMinAux_spec (inj : Injective s) (x : Fin m) :
    ∃ y, Reach s x y ∧ Least s y ∧
      orbitMinAux (finToArr s) x.val x.val x.val m = y.val := by
  obtain ⟨y, xy, eq⟩ := carry (s := s) (Reach.refl x) (Reach.refl x) m
  refine ⟨y, xy, fun z yz => ?_, eq⟩
  exact eq.symm.trans_le (orbitMinAux_le inj (xy.trans yz))

theorem orbitMinAux_iff (inj : Injective s) (x : Fin m) :
    orbitMinAux (finToArr s) x.val x.val x.val m = x.val ↔ Least s x := by
  obtain ⟨y, xy, least, eq⟩ := orbitMinAux_spec inj x
  rw [eq, Fin.val_inj]
  exact ⟨fun h => h ▸ least, fun hx => le_antisymm (least x (xy.symm inj)) (hx _ xy)⟩

/-- A reversal of the successor relation recovers walks in reverse order. -/
private theorem reverse_walk {u : Fin m → Fin m} (iu : Injective u) (it : Injective t)
    (undo : ∀ a, t (u (s a)) = u a) (path : Reach t (u x) (u y)) : Reach s y x := by
  obtain ⟨k, eq⟩ := path
  have cancel : t^[k] (u (s^[k] y)) = u y := by
    clear eq
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply' s, iterate_succ_apply t, undo, ih]
  exact ⟨k, iu ((it.iterate k) (cancel.trans eq.symm))⟩

/-- Map a minimum to the minimum of the relabelled orbit. Relabelling
itself need not preserve the linear order of the dart indices. -/
private theorem card_le [DecidablePred (Least s)] [DecidablePred (Least t)]
    {u : Fin m → Fin m} (iu : Injective u) (it : Injective t)
    (undo : ∀ a, t (u (s a)) = u a) :
    (Finset.univ.filter (Least s)).card ≤ (Finset.univ.filter (Least t)).card := by
  choose rep path least _ using orbitMinAux_spec it
  apply Finset.card_le_card_of_injOn (fun x => rep (u x))
  · exact fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, least _⟩
  · intro x hx y hy eq
    have left := (Finset.mem_filter.mp hx).2
    have right := (Finset.mem_filter.mp hy).2
    have px := path (u x)
    have py := path (u y)
    change rep (u x) = rep (u y) at eq
    rw [eq] at px
    exact le_antisymm (left y (reverse_walk iu it undo (py.trans (px.symm it))))
      (right x (reverse_walk iu it undo (px.trans (py.symm it))))

private theorem injective_of_reverse {u : Fin m → Fin m} (iu : Injective u)
    (undo : ∀ a, t (u (s a)) = u a) : Injective s := by
  intro x y eq
  apply iu
  rw [← undo x, ← undo y, eq]

theorem count_reverse (s t u : Fin m → Fin m) (iu : Injective u)
    (L : ∀ x, t (u (s x)) = u x) (R : ∀ x, s (u (t x)) = u x) :
    countOrbits (finToArr t) = countOrbits (finToArr s) := by
  classical
  have is := injective_of_reverse iu L
  have it := injective_of_reverse iu R
  rw [countOrbits_card t (Least t) (orbitMinAux_iff it),
    countOrbits_card s (Least s) (orbitMinAux_iff is)]
  exact le_antisymm (card_le iu is R) (card_le iu it L)

theorem count_inverse (s t : Fin m → Fin m) (L : ∀ i, t (s i) = i) (R : ∀ i, s (t i) = i) :
    countOrbits (finToArr t) = countOrbits (finToArr s) :=
  count_reverse s t id injective_id L R

theorem face_count_inverse {n : ℕ} (s t : Fin (2*n) → Fin (2*n))
    (L : ∀ i, t (s i) = i) (R : ∀ i, s (t i) = i) :
    countOrbits (facePermOf (finToArr t)) = countOrbits (facePermOf (finToArr s)) := by
  rw [facePermOf_finToArr t, facePermOf_finToArr s]
  apply count_reverse _ _ alphaFin (Function.Involutive.injective alphaFin_involutive)
  · intro x
    simp only [Function.comp_apply, alphaFin_involutive, L]
  · intro x
    simp only [Function.comp_apply, alphaFin_involutive, R]

end SphereEuler

/-- Reversing the vertex rotations preserves Euler characteristic. -/
theorem euler_inverse {n : ℕ} (s t : Fin (2*n) → Fin (2*n))
    (L : ∀ i, t (s i) = i) (R : ∀ i, s (t i) = i) :
    eulerChar (finToArr t) = eulerChar (finToArr s) := by
  simp only [eulerChar, mapVEF, finToArr_size, SphereEuler.count_inverse s t L R,
    SphereEuler.face_count_inverse s t L R]

end Db666.D2Geometry
