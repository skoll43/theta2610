import Db666Verify.GlobalTheorem

/-!
# SymmetryReduction: Abstract Orbit-Representative Refutation, Dihedral $D_6$ Action, & 12-Seed Collapse

Formally certifies the symmetry-reduction layer of the $\mathrm{DB}(6,6,6)$ thrackle
refutation architecture in pure Lean 4 core (`0 sorry`, `0` custom axioms,
`0 native_decide`, `0` warnings):

1. **Abstract Symmetry / Orbit-Representative Refutation (`ThrackleSymmetry`,
   `orbit_representative_refutation`, `orbit_representative_proofTree`)**:
   If a symmetry group `G` acts on candidate thrackle drawings preserving validity
   (`IsThrackle`), and every valid drawing can be mapped into a finite family of
   canonical representative classes `RepClass : Fin m → S → Prop`, then refuting
   every representative class (directly or via `ProofTree`) proves global
   non-existence `¬ ∃ s, IsThrackle s`.
2. **Dihedral Group $D_6$ (Order 12) on the 6-Cycle $C_1$ (`Fin 6`)**:
   Defines `D6Elem` (`r : Fin 6`, `flip : Bool`), group operations (`d6One`, `d6Mul`,
   `d6Inv`), and the action `d6Act : D6Elem → Fin 6 → Fin 6`; kernel-proves the
   action axioms (`d6Act_one`, `d6Act_mul`, `d6Act_inv_left`, `d6Act_inv_right`),
   bijectivity (`d6Act_bijective`), and graph-automorphism preservation of cyclic
   adjacency on $C_1$ (`d6_preserves_c6_adj`).
3. **Canonical Representative Collapse for `C6 #2` Orbit `#8` & 12 Seeds**:
   Instantiates orbit reduction on the 3 canonical `z_faces` `{0, 2, 7}` of
   `C6 #2` Orbit `#8` (`orbit8_zface_reduction`) and connects
   `orbit_representative_proofTree` to the 12 kernel-verified `C₆ ⊔ C₆` seeds
   (`seedCertOf_verified`) in `db666_symmetry_reduced_global_schema`.
-/

namespace Db666

/-! ## 1. Abstract Symmetry & Orbit-Representative Refutation -/

/--
A symmetry action of a type `G` on candidate thrackle drawings `S`
preserving the validity predicate `IsThrackle : S → Prop`.
-/
structure ThrackleSymmetry (G S : Type) (IsThrackle : S → Prop) where
  act : G → S → S
  act_preserves : ∀ g s, IsThrackle s → IsThrackle (act g s)

/--
**Theorem 1 (Orbit-Representative Refutation):**
If every valid thrackle drawing can be mapped by some `g : G` into one of `m`
canonical representative classes `RepClass k`, and every representative class
contains no valid drawing, then no valid thrackle drawing exists.
-/
theorem orbit_representative_refutation {G S : Type} {m : Nat}
    {IsThrackle : S → Prop}
    (sym : ThrackleSymmetry G S IsThrackle)
    (RepClass : Fin m → S → Prop)
    (h_cover : ∀ s, IsThrackle s → ∃ k : Fin m, ∃ g : G, RepClass k (sym.act g s))
    (h_refute : ∀ k : Fin m, ∀ s, IsThrackle s → ¬ RepClass k s) :
    ¬ ∃ s : S, IsThrackle s := by
  rintro ⟨s, hs⟩
  obtain ⟨k, g, hrep⟩ := h_cover s hs
  exact h_refute k (sym.act g s) (sym.act_preserves g s hs) hrep

/--
**Theorem 2 (Compositional `ProofTree` Orbit-Representative Refutation):**
Composes `orbit_representative_refutation` with `ProofTree.sound`: supplying a
`ProofTree` refutation for each canonical representative class `k : Fin m`
proves global non-existence `¬ ∃ s, IsThrackle s`.
-/
theorem orbit_representative_proofTree {G S : Type} {m : Nat}
    {IsThrackle : S → Prop}
    (sym : ThrackleSymmetry G S IsThrackle)
    (RepClass : Fin m → S → Prop)
    (h_cover : ∀ s, IsThrackle s → ∃ k : Fin m, ∃ g : G, RepClass k (sym.act g s))
    (h_trees : ∀ k : Fin m, ProofTree (fun s => IsThrackle s ∧ RepClass k s)) :
    ¬ ∃ s : S, IsThrackle s := by
  apply orbit_representative_refutation sym RepClass h_cover
  intro k s hs hrep
  exact ProofTree.sound (h_trees k) s ⟨hs, hrep⟩

/-! ## 2. Dihedral Group $D_6$ (Order 12) on the 6-Cycle $C_1$ (`Fin 6`) -/

/--
Element of the dihedral group $D_6$ (order 12) acting on the 6-cycle `Fin 6`:
- `flip = false`: rotation $x \mapsto (r + x) \bmod 6$
- `flip = true`: reflection $x \mapsto (r - x) \bmod 6$
-/
structure D6Elem where
  r : Fin 6
  flip : Bool
  deriving DecidableEq, BEq, Repr

/-- Identity element of $D_6$. -/
def d6One : D6Elem :=
  { r := ⟨0, by decide⟩, flip := false }

/-- Left action of $D_6$ on the vertices `Fin 6` of the 6-cycle $C_1$. -/
def d6Act (g : D6Elem) (x : Fin 6) : Fin 6 :=
  ⟨(if g.flip then g.r.val + (6 - x.val) else g.r.val + x.val) % 6,
    Nat.mod_lt _ (by decide)⟩

/-- Group multiplication in $D_6$ matching composition of `d6Act`. -/
def d6Mul (g h : D6Elem) : D6Elem :=
  { r := ⟨(if g.flip then g.r.val + (6 - h.r.val) else g.r.val + h.r.val) % 6,
      Nat.mod_lt _ (by decide)⟩
    flip := xor g.flip h.flip }

/-- Group inverse in $D_6$: reflections are involutions; rotations invert to `(6 - r) % 6`. -/
def d6Inv (g : D6Elem) : D6Elem :=
  { r := if g.flip then g.r else ⟨(6 - g.r.val) % 6, Nat.mod_lt _ (by decide)⟩
    flip := g.flip }

/-- Exhaustive list of all 12 elements of $D_6$. -/
def d6All : List D6Elem :=
  [ { r := ⟨0, by decide⟩, flip := false }, { r := ⟨1, by decide⟩, flip := false }
  , { r := ⟨2, by decide⟩, flip := false }, { r := ⟨3, by decide⟩, flip := false }
  , { r := ⟨4, by decide⟩, flip := false }, { r := ⟨5, by decide⟩, flip := false }
  , { r := ⟨0, by decide⟩, flip := true  }, { r := ⟨1, by decide⟩, flip := true  }
  , { r := ⟨2, by decide⟩, flip := true  }, { r := ⟨3, by decide⟩, flip := true  }
  , { r := ⟨4, by decide⟩, flip := true  }, { r := ⟨5, by decide⟩, flip := true  } ]

theorem d6All_length : d6All.length = 12 := by decide

/-- Action of the identity element `d6One` is the identity on `Fin 6`. -/
theorem d6Act_one (x : Fin 6) : d6Act d6One x = x := by
  rcases x with ⟨xv, hx⟩
  apply Fin.ext
  dsimp [d6Act, d6One]
  omega

/-- `d6Act` is a left group action of `D6Elem` on `Fin 6`. -/
theorem d6Act_mul (g h : D6Elem) (x : Fin 6) :
    d6Act (d6Mul g h) x = d6Act g (d6Act h x) := by
  rcases g with ⟨⟨gr, hgr⟩, gf⟩
  rcases h with ⟨⟨hr, hhr⟩, hf⟩
  rcases x with ⟨xv, hxv⟩
  apply Fin.ext
  cases gf <;> cases hf <;> dsimp [d6Act, d6Mul, xor] <;> omega

/-- Left inverse law for `d6Act`: `d6Act (d6Inv g) (d6Act g x) = x`. -/
theorem d6Act_inv_left (g : D6Elem) (x : Fin 6) :
    d6Act (d6Inv g) (d6Act g x) = x := by
  rcases g with ⟨⟨gr, hgr⟩, gf⟩
  rcases x with ⟨xv, hxv⟩
  apply Fin.ext
  cases gf <;> dsimp [d6Act, d6Inv] <;> omega

/-- Right inverse law for `d6Act`: `d6Act g (d6Act (d6Inv g) x) = x`. -/
theorem d6Act_inv_right (g : D6Elem) (x : Fin 6) :
    d6Act g (d6Act (d6Inv g) x) = x := by
  rcases g with ⟨⟨gr, hgr⟩, gf⟩
  rcases x with ⟨xv, hxv⟩
  apply Fin.ext
  cases gf <;> dsimp [d6Act, d6Inv] <;> omega

/-- Every element of $D_6$ acts bijectively (injectively and surjectively) on `Fin 6`. -/
theorem d6Act_bijective (g : D6Elem) :
    (∀ x y : Fin 6, d6Act g x = d6Act g y → x = y) ∧
    (∀ y : Fin 6, ∃ x : Fin 6, d6Act g x = y) := by
  constructor
  · intro x y hxy
    have h := congrArg (d6Act (d6Inv g)) hxy
    rw [d6Act_inv_left, d6Act_inv_left] at h
    exact h
  · intro y
    exact ⟨d6Act (d6Inv g) y, d6Act_inv_right g y⟩

/-- Cyclic adjacency on the 6-cycle $C_1$ (`Fin 6`). -/
def c6Adj (a b : Fin 6) : Prop :=
  (a.val + 1) % 6 = b.val ∨ (b.val + 1) % 6 = a.val

/--
**Theorem 3 ($D_6$ Acts by Graph Automorphisms on $C_1$):**
Every element `g : D6Elem` preserves cyclic adjacency on `Fin 6`.
-/
theorem d6_preserves_c6_adj (g : D6Elem) (a b : Fin 6) :
    c6Adj a b → c6Adj (d6Act g a) (d6Act g b) := by
  rcases g with ⟨⟨gr, hgr⟩, gf⟩
  rcases a with ⟨av, hav⟩
  rcases b with ⟨bv, hbv⟩
  intro hadj
  cases gf with
  | false =>
    dsimp [c6Adj, d6Act] at hadj ⊢
    rcases hadj with h1 | h2
    · left; omega
    · right; omega
  | true =>
    dsimp [c6Adj, d6Act] at hadj ⊢
    rcases hadj with h1 | h2
    · right; omega
    · left; omega

/-! ## 3. Canonical Representative Collapse for `C6 #2` Orbit `#8` & 12 Seeds -/

/-- The 3 canonical `z_face` representatives `{0, 2, 7}` of `C6 #2` Orbit `#8`. -/
def orbit8ZFace : Fin 3 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 7

/--
**Theorem 4 (`C6 #2` Orbit `#8` 3-Face Canonical Representative Reduction):**
Under any symmetry action `sym` on `InOrbit8` for which every drawing in
`C6 #2` Orbit `#8` is equivalent to one of the 3 canonical `z_faces` `{0, 2, 7}`,
refuting those 3 canonical representatives via `ProofTree` refutes the entire
`C6 #2` Orbit `#8` class.
-/
theorem orbit8_zface_reduction {G S : Type}
    {InOrbit8 : S → Prop}
    (sym : ThrackleSymmetry G S InOrbit8)
    (zFaceOf : S → Nat)
    (h_orbit : ∀ s, InOrbit8 s → ∃ k : Fin 3, ∃ g : G, zFaceOf (sym.act g s) = orbit8ZFace k)
    (h_trees : ∀ k : Fin 3, ProofTree (fun s => InOrbit8 s ∧ zFaceOf s = orbit8ZFace k)) :
    ¬ ∃ s : S, InOrbit8 s :=
  orbit_representative_proofTree sym (fun k s => zFaceOf s = orbit8ZFace k) h_orbit h_trees

/--
**Theorem 5 (Symmetry-Reduced Global Non-Existence Schema for $\mathrm{DB}(6,6,6)$):**
Composes `orbit_representative_proofTree` with `seedCertOf_verified` (`Fin 12`
kernel-verified `C₆ ⊔ C₆` seeds from `GlobalTheorem.lean`) and `db666_degree_sequence`:
if every valid $\mathrm{DB}(6,6,6)$ thrackle is symmetry-equivalent to one of the
12 verified `C₆ ⊔ C₆` seeds and each seed admits a `ProofTree` refutation, then
no thrackle drawing of $\mathrm{DB}(6,6,6)$ exists.
-/
theorem db666_symmetry_reduced_global_schema {G S : Type}
    {IsDB666Thrackle : S → Prop}
    (sym : ThrackleSymmetry G S IsDB666Thrackle)
    (SeedClass : Fin 12 → S → Prop)
    (h_cover : ∀ s, IsDB666Thrackle s → ∃ k : Fin 12, ∃ g : G, SeedClass k (sym.act g s))
    (h_seeds : ∀ k : Fin 12,
      verifySeedCert (seedCertOf k) = true →
      db666Edges.size = 18 ∧
      ((List.range 17).filter (fun v => db666Deg v == 3)).length = 2 ∧
      ((List.range 17).filter (fun v => db666Deg v == 2)).length = 15 →
      ProofTree (fun s : S => IsDB666Thrackle s ∧ SeedClass k s)) :
    ¬ ∃ s : S, IsDB666Thrackle s := by
  have hdeg := db666_degree_sequence
  have hspec :
      db666Edges.size = 18 ∧
      ((List.range 17).filter (fun v => db666Deg v == 3)).length = 2 ∧
      ((List.range 17).filter (fun v => db666Deg v == 2)).length = 15 :=
    ⟨hdeg.1, hdeg.2.2.2.1, hdeg.2.2.2.2.1⟩
  exact orbit_representative_proofTree sym SeedClass h_cover
    (fun k => h_seeds k (seedCertOf_verified k) hspec)

end Db666
