import R3SchoenfliesProof
import R3Realization
import R3Straightening

/-!
# Reidemeister III and the SAT prefix on the concrete sphere

The construction of a replacement, normalization and satisfiability
of the prefix use no oracle for moves or clause certificates. Only
the final conditional reduction below mentions the remaining clauses
and the leaf refutations.
-/

namespace Db666.R3

open D2Geometry SphereReduction Theta2610Encoder KSignedSum

variable {U : Drawing} {A : Chart U} {t : Triple} {P : Pattern}

/-- The alignment is retained at every parameter of the three sides.
The square and its cuts can be chosen compatibly with the six branches. -/
theorem extend_alignment {ht : t.Valid} {S : Square A ht}
    (L : Alignment S true) (free : Free (read A) t) :
    ∃ N : Neighborhood A ht, ∃ X : Extensions N, X.b = true ∧
      ∀ z, Template.level true z = 0 → X.L.J z = L.J z :=
  L.extensions relative_schoenflies free

theorem free_extensions (pole : Oriented A) (ht : t.Valid) (free : Free (read A) t) :
    ∃ B : Chart U, Oriented B ∧ Matches (read A) (read B) ∧
      ∃ N : Neighborhood B ht, Nonempty (Extensions N) :=
  extensions_of_free relative_schoenflies pole ht free

theorem straightening : Straightening := straightening_of_schoenflies relative_schoenflies

theorem free_site (pole : Oriented A) (ht : t.Valid) (free : Free (read A) t) :
    ∃ B : Chart U, Oriented B ∧ Matches (read A) (read B) ∧ Nonempty (Site t B) :=
  site_of_free relative_schoenflies pole ht free

theorem free_redraw (pole : Oriented A) (ht : t.Valid) (free : Free (read A) t) :
    ∃ V : Drawing, ∃ B : Chart V, Redrawn t A B :=
  redraw_of_free relative_schoenflies pole ht free

theorem free_flip (h : Drawn P) (ht : t.Valid) (free : Free P t) :
    Drawn (flip P t ht) :=
  h.flip_free relative_schoenflies ht free

theorem patches : PatchExists := patches_of_schoenflies relative_schoenflies

theorem local_move : LocalMove := move_of_schoenflies relative_schoenflies

theorem minimum_normal (h : Drawn P) (mn : Minimum P) : Normal P :=
  mn.normal_of_drawn relative_schoenflies h

theorem fit_at_minimum : FitAtMinimum := fit_minimum_of_schoenflies relative_schoenflies

theorem no_isolated_obstruction (s : SgnVec) : ¬ IsolatedObstruction s :=
  no_isolated_of_schoenflies relative_schoenflies s

theorem normal_representative (h : Drawn P) :
    ∃ Q n, Moves P n Q ∧ n ≤ 508 ∧ signs Q = signs P ∧
      Drawn Q ∧ Normal Q ∧ Model (primaryAssign Q) :=
  representative local_move h

/-- The assignment agrees with all primaries of an actual final chart
and with the signs of the initial chart. -/
theorem normalized_chart (pole : Oriented A) :
    ∃ V : Drawing, ∃ B : Chart V, ∃ a : Assign, Oriented B ∧ Normal (read B) ∧
      signs (read B) = signs (read A) ∧ Agrees 1939 (primaryAssign (read B)) a ∧
      fullPrefix.eval a = true := by
  obtain ⟨Q,_,_,_,same,⟨V,B,first,m⟩,norm,_,_,a,keep,sat⟩ :=
    normal_representative (P := read A) ⟨U,A,pole,Matches.refl _⟩
  exact ⟨V,B,a,first,m.normal norm,(congrArg bits m.primary.symm).trans same,
    m.primary ▸ keep,sat⟩

theorem sat_same_signs (pole : Oriented A) : SatWith (signs (read A)) := by
  obtain ⟨_,_,a,_,_,same,keep,sat⟩ := normalized_chart pole
  rw [← same]
  exact ⟨a,funext fun i => keep _ (show i.val + 1 < 1939 by omega),sat⟩

theorem sat (U : Drawing) : ∃ a, fullPrefix.eval a = true :=
  sat_of_move local_move U

/-- The remaining clauses may rely on geometric properties of the
actual normalized representative, including its orders of crossings. -/
theorem checked_normal (db : FastClauseDB) (rest : CNF) (F : SgnVec → Prop)
    (ok : R3.layout db rest = true) (leaves : Leaves db)
    (choose : Selects fun a => F (bits a))
    (tail : ∀ (V : Drawing) (B : Chart V), Oriented B → Normal (read B) →
      F (signs (read B)) → ∃ b, Agrees 1939 (primaryAssign (read B)) b ∧ rest.eval b = true) :
    ¬ Nonempty Drawing := by
  intro drawing
  obtain ⟨U,A,first,good⟩ := choose drawing
  obtain ⟨V,B,_,pole,norm,same,_,_⟩ := normalized_chart first
  have real : Drawn (read B) := ⟨V,B,pole,Matches.refl _⟩
  obtain ⟨_,keep,sat⟩ := tail V B pole norm (same.symm ▸ (show F (signs (read A)) from good))
  obtain ⟨g,_,all⟩ := R3.join ok (extend real.k13 norm) keep sat
  exact theta2610_293_cubes_global_unsat_fast db leaves g all

end Db666.R3

namespace Db666.D2Geometry.Concrete

theorem theta_sat_r3 (U : TopologicalS2Thrackle model theta2610SimpleGraph) :
    ∃ a : Assign, R3.fullPrefix.eval a = true :=
  R3.sat U

end Db666.D2Geometry.Concrete

#print axioms Db666.R3.extend_alignment
#print axioms Db666.R3.free_extensions
#print axioms Db666.R3.straightening
#print axioms Db666.R3.free_site
#print axioms Db666.R3.free_redraw
#print axioms Db666.R3.free_flip
#print axioms Db666.R3.patches
#print axioms Db666.R3.local_move
#print axioms Db666.R3.minimum_normal
#print axioms Db666.R3.fit_at_minimum
#print axioms Db666.R3.no_isolated_obstruction
#print axioms Db666.R3.normal_representative
#print axioms Db666.R3.normalized_chart
#print axioms Db666.R3.sat_same_signs
#print axioms Db666.R3.sat
#print axioms Db666.R3.checked_normal
#print axioms Db666.D2Geometry.Concrete.theta_sat_r3
