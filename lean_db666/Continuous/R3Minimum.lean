import R3Replacement

/-!
# The remaining geometric alternative at minimum potential

Start at any oriented chart. Among represented patterns with its signs,
choose one of least potential. If the extended SAT prefix cannot be
satisfied with these signs, this produces an actual empty triangle for
which no square replacement can exist, even after changing charts.
-/

namespace Db666.R3

open D2Geometry SphereReduction Theta2610Encoder KSignedSum

def SatWith (s : SgnVec) : Prop :=
  ∃ g : Assign, bits g = s ∧ fullPrefix.eval g = true

def Minimum (P : Pattern) : Prop :=
  ∀ Q, Drawn Q → signs Q = signs P → potential P ≤ potential Q

theorem minimum_exists {P : Pattern} (h : Drawn P) :
    ∃ Q, Drawn Q ∧ signs Q = signs P ∧ Minimum Q := by
  classical
  let attainable := fun n => ∃ Q, Drawn Q ∧ signs Q = signs P ∧ potential Q = n
  have hit : ∃ n, attainable n := ⟨_,P,h,rfl,rfl⟩
  obtain ⟨Q,hq,s,eq⟩ := Nat.find_spec hit
  refine ⟨Q,hq,s,fun X hx sx => ?_⟩
  rw [eq]
  exact Nat.find_min' hit ⟨X,hx,sx.trans s,rfl⟩

theorem Matches.measure {P Q : Pattern} (m : Matches P Q) : potential P = potential Q := by
  unfold potential inversions
  apply congrArg List.length
  apply List.filter_congr
  intro t ht
  obtain ⟨_,lt,ab,ac,_⟩ := (mem_triples t).mp ht
  rw [m.order _ _ _ ab ac lt.ne]

theorem Minimum.no_step {P Q : Pattern} (min : Minimum P) (s : Step P Q) (h : Drawn Q) : False := by
  have le := min _ h (signs_eq s.preserved.1)
  exact (Nat.lt_succ_self _).not_ge (s.drop.le.trans le)

theorem Drawn.sat {P : Pattern} (h : Drawn P) (norm : Normal P) : SatWith (signs P) := by
  obtain ⟨_,_,g,keep,ok⟩ := extend h.k13 norm
  exact ⟨g, funext fun i => keep _ (show i.val + 1 < 1939 by omega),ok⟩

/-- A concrete witness to the only missing local construction. The last
field ranges over *all* oriented charts with these primary readings. -/
def Obstruction (s : SgnVec) : Prop :=
  ∃ (U : Drawing) (A : Chart U), Oriented A ∧ signs (read A) = s ∧ Minimum (read A) ∧
    ∃ (t : Triple) (ht : t.Valid), Free (read A) t ∧
      (read A).crossOrder t.a t.b t.c = false ∧
      (∃ W Z, EmptySide A ht W Z) ∧
      ∀ (U' : Drawing) (A' : Chart U'), Oriented A' → Matches (read A) (read A') →
        ∀ (V : Drawing) (B : Chart V), IsEmpty (Patch t A' B)

theorem minimum_alternative (sep : Separation) {P : Pattern} (h : Drawn P) :
    SatWith (signs P) ∨ Obstruction (signs P) := by
  obtain ⟨Q,real,s,min⟩ := minimum_exists h
  by_cases normal : Normal Q
  · exact .inl (s ▸ real.sat normal)
  obtain ⟨U,A,pole,m⟩ := real
  have eq : signs Q = signs (read A) := congrArg bits m.primary
  have minimal : Minimum (read A) := fun X hx sx =>
    m.measure.symm.trans_le (min X hx (sx.trans eq.symm))
  rw [normal_iff_sink,isR3Sink,not_not] at normal
  obtain ⟨_,t,ht,free,bad,rfl⟩ := normal
  have f := m.free ht free
  have wrong := (m.order t.a t.b t.c ht.2.2.1 ht.2.2.2.1 ht.2.1.ne).symm.trans bad
  refine .inr ⟨U,A,pole,eq.symm.trans s,minimal,t,ht,f,wrong,
    empty_side A sep (Concrete.exactArcs U) ht f,?_⟩
  intro U' A' first matchA V B
  refine ⟨fun patch => minimal.no_step (Q := flip (read A) t ht)
    ⟨t,ht,f,wrong,rfl⟩ ⟨V,B,patch.oriented first,?_⟩⟩
  exact ((patch.redrawn first).transfer matchA).matches ht f

end Db666.R3
