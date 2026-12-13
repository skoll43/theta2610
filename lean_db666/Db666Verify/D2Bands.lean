/-!
# D2-01. Boundary surgery for a thickened path

The input consists of the clockwise boundaries of three oriented vertex
disks and two rectangular bands. The seam labels identify the two ends of
each attachment interval. The two incident pieces read its ends in opposite
orders. Marks lie on the open exposed arcs, in local traversal order.

This is a combinatorial calculation of the boundary of the glued pieces.
The existence of the adapted pieces in the sphere is a geometric input.
-/

namespace Db666.D2Bands

variable {α : Type}

/-- Crossing labels in path order, endpoint corners in clockwise order,
and the two clockwise sectors of the hub. All six lists may be empty. -/
structure Layout (α : Type) where
  e1 : List α
  e2 : List α
  v1 : List α
  v2 : List α
  top : List α
  bot : List α

inductive Seam where
  | v1 | u1 | u2 | v2
  deriving DecidableEq

abbrev Point := Seam × Bool

inductive Arc (α : Type) where
  | seam (id : Seam) (forward : Bool)
  | rim (src dst : Point) (stretch : Fin 8) (marks : List α)

def Arc.start : Arc α → Point
  | .seam s dir => (s, !dir)
  | .rim x _ _ _ => x

def Arc.stop : Arc α → Point
  | .seam s dir => (s, dir)
  | .rim _ y _ _ => y

private def isSeam (s : Seam) (dir : Bool) : Arc α → Bool
  | .seam t f => decide (s = t ∧ dir = f)
  | .rim .. => false

/-- Find the marked interval in a linear representative of a cyclic word. -/
private def splitSeam (s : Seam) (dir : Bool) :
    List (Arc α) → Option (List (Arc α) × List (Arc α))
  | [] => none
  | a :: rest =>
    if isSeam s dir a then some ([], rest)
    else (splitSeam s dir rest).map fun (before, after) => (a :: before, after)

/-- Removing an interval leaves the path from its end to its beginning. -/
def cut (s : Seam) (dir : Bool) (w : List (Arc α)) : Option (List (Arc α)) :=
  (splitSeam s dir w).map fun (before, after) => after ++ before

/-- Keep the clockwise order on both exposed paths. Only the intervals
to be identified have opposite directions. -/
def glue (s : Seam) (first second : List (Arc α)) : Option (List (Arc α)) := do
  let p ← cut s true first
  let q ← cut s false second
  return p ++ q

private theorem isSeam_iff (s : Seam) (dir : Bool) (a : Arc α) :
    isSeam s dir a = true ↔ a = .seam s dir := by
  cases a <;> simp [isSeam]
  exact and_congr eq_comm eq_comm

private theorem splitSeam_at (s : Seam) (dir : Bool) (xs ys : List (Arc α))
    (h : Arc.seam s dir ∉ xs) :
    splitSeam s dir (xs ++ .seam s dir :: ys) = some (xs, ys) := by
  induction xs with
  | nil => simp [splitSeam, isSeam_iff]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    simp [splitSeam, isSeam_iff, Ne.symm h.1, ih h.2]

/-- A mark can be anywhere on the cyclic word. Starting at the mark
or taking any other linear representative gives the same exposed path. -/
theorem cut_at (s : Seam) (dir : Bool) (xs ys : List (Arc α))
    (h : Arc.seam s dir ∉ xs) :
    cut s dir (xs ++ .seam s dir :: ys) = cut s dir (.seam s dir :: (ys ++ xs)) := by
  simp [cut, splitSeam_at s dir xs ys h, splitSeam, isSeam_iff]

private theorem splitSeam_spec (s : Seam) (dir : Bool) (w xs ys : List (Arc α))
    (h : splitSeam s dir w = some (xs, ys)) :
    w = xs ++ .seam s dir :: ys := by
  induction w generalizing xs ys with
  | nil => contradiction
  | cons a rest ih =>
    rw [splitSeam] at h
    split at h
    · rename_i ha
      cases h
      rw [(isSeam_iff s dir a).mp ha]
      rfl
    · obtain ⟨⟨x, y⟩, hs, heq⟩ := Option.map_eq_some_iff.mp h
      cases heq
      rw [ih x _ hs]
      rfl

theorem cut_spec {s : Seam} {dir : Bool} {w p : List (Arc α)}
    (h : cut s dir w = some p) :
    ∃ xs ys, w = xs ++ .seam s dir :: ys ∧ p = ys ++ xs := by
  obtain ⟨⟨xs, ys⟩, hs, heq⟩ := Option.map_eq_some_iff.mp h
  exact ⟨xs, ys, splitSeam_spec s dir w xs ys hs, heq.symm⟩

/-- Matching endpoints under concatenation, including the closing step. -/
def Walk (p : Point) : List (Arc α) → Point → Prop
  | [], q => p = q
  | a :: rest, q => p = a.start ∧ Walk a.stop rest q

def Simple (w : List (Arc α)) : Prop :=
  (∃ p, Walk p w p) ∧ (w.map Arc.start).Nodup

theorem walk_append (p q : Point) (xs ys : List (Arc α)) :
    Walk p (xs ++ ys) q ↔ ∃ z, Walk p xs z ∧ Walk z ys q := by
  induction xs generalizing p with
  | nil => simp [Walk]
  | cons a xs ih =>
    simp only [List.cons_append, Walk, ih]
    constructor
    · rintro ⟨hp, z, hx, hy⟩
      exact ⟨z, ⟨hp, hx⟩, hy⟩
    · rintro ⟨z, ⟨hp, hx⟩, hy⟩
      exact ⟨hp, z, hx, hy⟩

/-- The cut path omits the initial point of the seam from its list of
starts. Each of the two glued paths omits a different seam endpoint. -/
theorem cut_simple {s : Seam} {dir : Bool} {w p : List (Arc α)}
    (hw : Simple w) (h : cut s dir w = some p) :
    Walk (s, dir) p (s, !dir) ∧ (s, !dir) ∉ p.map Arc.start ∧
    (p.map Arc.start).Nodup ∧ ∀ x ∈ p.map Arc.start, x ∈ w.map Arc.start := by
  obtain ⟨xs, ys, rfl, rfl⟩ := cut_spec h
  obtain ⟨⟨origin, walk⟩, nodup⟩ := hw
  obtain ⟨z, before, after⟩ := (walk_append ..).mp walk
  obtain ⟨rfl, tail⟩ := after
  have hp := (List.perm_append_comm (l₁ := xs) (l₂ := .seam s dir :: ys)).map Arc.start
  have hn := hp.nodup_iff.mp nodup
  change ((s, !dir) :: (ys ++ xs).map Arc.start).Nodup at hn
  refine ⟨(walk_append ..).mpr ⟨origin, tail, before⟩,
    (List.nodup_cons.mp hn).1, (List.nodup_cons.mp hn).2, ?_⟩
  exact fun x hx => hp.mem_iff.mpr (List.mem_cons_of_mem _ hx)

/-- Surgery along an interval common to two otherwise disjoint simple
boundaries produces one simple closed walk. No exposed path is reversed. -/
theorem glue_simple {s : Seam} {x y z : List (Arc α)}
    (hx : Simple x) (hy : Simple y)
    (shared : ∀ p ∈ x.map Arc.start, p ∈ y.map Arc.start → p.1 = s)
    (h : glue s x y = some z) : Simple z := by
  obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, heq⟩ := Option.bind_eq_some_iff.mp rest
  change some (p ++ q) = some z at heq
  cases heq
  obtain ⟨fp, omit₁, unique₁, sub₁⟩ := cut_simple hx hp
  obtain ⟨fq, omit₂, unique₂, sub₂⟩ := cut_simple hy hq
  refine ⟨⟨(s, true), (walk_append ..).mpr ⟨(s, false), fp, fq⟩⟩, ?_⟩
  rw [List.map_append, List.nodup_append]
  refine ⟨unique₁, unique₂, ?_⟩
  rintro ⟨t, dir⟩ ht _ ht' rfl
  have eq : t = s := shared _ (sub₁ _ ht) (sub₂ _ ht')
  subst t
  cases dir
  · exact omit₁ ht
  · exact omit₂ ht'

def endDisk (s : Seam) (k : Fin 8) (xs : List α) : List (Arc α) :=
  [.seam s true, .rim (s, true) (s, false) k xs]

def band (s t : Seam) (left right : Fin 8) (xs : List α) : List (Arc α) :=
  [.seam s false, .rim (s, false) (t, true) left xs,
   .seam t false, .rim (t, false) (s, true) right xs.reverse]

def hub (d : Layout α) : List (Arc α) :=
  [.seam .u1 true, .rim (.u1, true) (.u2, false) 1 d.top,
   .seam .u2 true, .rim (.u2, true) (.u1, false) 5 d.bot]

theorem end_simple (s : Seam) (k : Fin 8) (xs : List α) :
    Simple (endDisk s k xs) := by
  refine ⟨⟨(s, false), ?_⟩, ?_⟩ <;> simp [endDisk, Walk, Arc.start, Arc.stop]

theorem band_simple (s t : Seam) (h : s ≠ t) (left right : Fin 8) (xs : List α) :
    Simple (band s t left right xs) := by
  refine ⟨⟨(s, true), ?_⟩, ?_⟩ <;> simp [band, Walk, Arc.start, Arc.stop, h]

theorem hub_simple (d : Layout α) : Simple (hub d) := by
  refine ⟨⟨(.u1, false), ?_⟩, ?_⟩ <;> simp [hub, Walk, Arc.start, Arc.stop]

/-- First attach each end disk to its band. Attach the two resulting
pieces at the distinct seams of the hub. -/
def boundary (d : Layout α) : Option (List (Arc α)) := do
  let left ← glue .v1 (endDisk .v1 7 d.v1) (band .v1 .u1 0 6 d.e1)
  let right ← glue .v2 (endDisk .v2 3 d.v2) (band .u2 .v2 2 4 d.e2)
  let first ← glue .u1 (hub d) left
  glue .u2 first right

def strips (w : List (Arc α)) : List (Fin 8 × List α) :=
  w.filterMap fun a => match a with
    | .seam .. => none
    | .rim _ _ k xs => some (k, xs)

def Arc.exposed : Arc α → Bool
  | .seam .. => false
  | .rim .. => true

/-- The four surgeries succeed. At each stage the two pieces meet only
at the endpoints of the current interval. The final walk has eight arcs
and contains no residual seam, even when a corner has no marked ports. -/
theorem boundary_simple (d : Layout α) :
    ∃ w, boundary d = some w ∧ Simple w ∧ w.length = 8 ∧ w.all Arc.exposed = true := by
  let left := (glue .v1 (endDisk .v1 7 d.v1) (band .v1 .u1 0 6 d.e1)).getD []
  let right := (glue .v2 (endDisk .v2 3 d.v2) (band .u2 .v2 2 4 d.e2)).getD []
  let first := (glue .u1 (hub d) left).getD []
  let result := (glue .u2 first right).getD []
  have hl : Simple left := by
    refine glue_simple (s := .v1) (end_simple .v1 7 d.v1)
      (band_simple .v1 .u1 (by decide) 0 6 d.e1) ?_ rfl
    simp [endDisk, Arc.start]
  have hr : Simple right := by
    refine glue_simple (s := .v2) (end_simple .v2 3 d.v2)
      (band_simple .u2 .v2 (by decide) 2 4 d.e2) ?_ rfl
    simp [endDisk, Arc.start]
  have hf : Simple first := by
    refine glue_simple (s := .u1) (hub_simple d) hl ?_ rfl
    intro p hp hq
    change p ∈ [(.v1, true), (.v1, false), (.u1, true), (.u1, false)] at hq
    simp [hub, Arc.start] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> first | rfl | simp at hq
  refine ⟨result, rfl, glue_simple (s := .u2) hf hr ?_ rfl, rfl, rfl⟩
  intro p hp hq
  change p ∈ [(.u1, true), (.u2, false), (.u2, true), (.u1, false),
    (.v1, true), (.v1, false)] at hp
  change p ∈ [(.v2, true), (.v2, false), (.u2, true), (.u2, false)] at hq
  simp at hp hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | rfl | simp at hp

/-- Start just after the second hub seam. The exposed arcs follow the
positive orientation of the complementary disk, including empty stretches. -/
theorem boundary_strips (d : Layout α) :
    (boundary d).map strips = some
      [(5, d.bot), (6, d.e1.reverse), (7, d.v1), (0, d.e1),
       (1, d.top), (2, d.e2), (3, d.v2), (4, d.e2.reverse)] := by
  rfl

end Db666.D2Bands
