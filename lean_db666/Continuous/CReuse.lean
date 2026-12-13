import WAfter

/-!
# Reusing one refutation on many cubes

A local refutation needs a table that can be realized on the same primary
variables as the normalized drawing. The choice of auxiliary variables may
depend on the table. The only information shared between tables is a cut on
the primary variables. No file identity assumption appears in this interface.
-/

namespace Db666.ThetaT.LBatch.Reuse

open D2Geometry SphereReduction KSignedSum Theta2610Encoder

def Primary (c : Clause) : Prop :=
  (c.all fun l => decide (l.var < 1939)) = true

def Excluded (c : Clause) : Prop :=
  ∀ {U : Drawing} {chart : R3.Chart U}, ThetaSym.Ready chart →
    SatisfiesAllTris (primaryAssign (R3.read chart)) graphs →
    ∀ {a}, Agrees 1939 (primaryAssign (R3.read chart)) a → ¬ cubeSat a c = true

/-- An assignment satisfying a target cube satisfies every listed subcube,
even if its literals are ordered differently. -/
def extendsCube (target sub : Clause) : Bool :=
  sub.all fun l => target.contains l

def blocking (c : Clause) : Clause := c.map Lit.neg

theorem transfer {a b : Assign} {c : Clause}
    (primary : Primary c) (same : Agrees 1939 a b)
    (h : cubeSat a c = true) : cubeSat b c = true := by
  apply List.all_eq_true.mpr
  intro l hl
  have lo := of_decide_eq_true (List.all_eq_true.mp primary l hl)
  simpa only [Lit.eval,same _ lo] using List.all_eq_true.mp h l hl

theorem of_table {c : Clause} {table : ClauseDB}
    (primary : Primary c)
    (supply : ∀ {U : Drawing} {chart : R3.Chart U}, ThetaSym.Ready chart →
      SatisfiesAllTris (primaryAssign (R3.read chart)) graphs →
      ∃ b, Agrees 1939 (primaryAssign (R3.read chart)) b ∧ dbEval b table = true)
    (refute : ∀ {b}, dbEval b table = true → cubeSat b c = true → False) :
    Excluded c := by
  intro U chart ready parity a keep sat
  obtain ⟨b,hb,rows⟩ := supply ready parity
  exact refute rows (transfer primary (fun i hi => (hb i hi).trans (keep i hi).symm) sat)

theorem subset {target sub : Clause} {a : Assign}
    (fits : extendsCube target sub = true) (sat : cubeSat a target = true) :
    cubeSat a sub = true :=
  List.all_eq_true.mpr fun l hl =>
    List.all_eq_true.mp sat l (List.contains_iff_mem.mp (List.all_eq_true.mp fits l hl))

theorem lift {target sub : Clause} (bad : Excluded sub)
    (fits : extendsCube target sub = true) : Excluded target := by
  intro U chart ready parity a keep sat
  exact bad ready parity keep (subset fits sat)

/-- The cut may be added to any later table on the same primary assignment. -/
theorem blocking_sat {a : Assign} {c : Clause} (bad : ¬ cubeSat a c = true) :
    (blocking c).eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro no
  apply bad
  refine List.all_eq_true.mpr fun l hl => ?_
  apply Bool.eq_true_of_not_eq_false
  intro off
  have on : (blocking c).eval a = true := List.any_eq_true.mpr
    ⟨l.neg, List.mem_map_of_mem (f := Lit.neg) hl, by simp [lit_eval_neg,off]⟩
  exact Bool.noConfusion (on.symm.trans no)

theorem add_row {c : Clause} (bad : Excluded c)
    {U : Drawing} {chart : R3.Chart U} (ready : ThetaSym.Ready chart)
    (parity : SatisfiesAllTris (primaryAssign (R3.read chart)) graphs)
    {a : Assign} (keep : Agrees 1939 (primaryAssign (R3.read chart)) a)
    {rows : ClauseDB} (sat : dbEval a rows = true) (k : Nat) :
    dbEval a ((k,blocking c) :: rows) = true :=
  Bool.and_eq_true_iff.mpr ⟨blocking_sat (bad ready parity keep),sat⟩

/-- Any successful match suffices. No proof duplication per target. -/
theorem cover {proved targets : List Clause} (valid : ∀ c ∈ proved, Excluded c)
    (matchesAll : (targets.all fun t => proved.any (extendsCube t)) = true) :
    ∀ t ∈ targets, Excluded t := by
  intro t ht
  obtain ⟨c, hc, fits⟩ := List.any_eq_true.mp (List.all_eq_true.mp matchesAll t ht)
  exact lift (valid c hc) fits

end Db666.ThetaT.LBatch.Reuse
