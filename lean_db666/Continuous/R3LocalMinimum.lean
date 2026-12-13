import R3Local

/-!
# A minimal obstruction with a finite empty square and six cuts

Minimize among realizable patterns with the same signs. The only
straightening that needs to be ruled in is one at a minimum, at a
single free inversion, for one possible choice of an isolated region.
-/

namespace Db666.R3

open D2Geometry SphereReduction Theta2610Encoder KSignedSum

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid}

theorem Matches.minimum {P Q : Pattern} (m : Matches P Q) (minP : Minimum P) : Minimum Q := by
  intro X drawn same
  exact m.measure.symm.trans_le (minP X drawn (same.trans (congrArg bits m.primary).symm))

theorem Minimum.no_site (minA : Minimum (read A)) (pole : Oriented A)
    (ht : t.Valid) (free : Free (read A) t) (bad : (read A).crossOrder t.a t.b t.c = false) :
    IsEmpty (Site t A) := by
  refine ⟨fun W => minA.no_step (Q := flip (read A) t ht) ⟨t,ht,free,bad,rfl⟩ ?_⟩
  exact ((W.replacement ht).realizes ht pole).1

theorem no_fit_of_no_site (empty : IsEmpty (Site t A)) (N : Neighborhood A ht) :
    IsEmpty (Fit N.cuts N.R) :=
  ⟨fun H => (N.site H).elim empty.false⟩

def IsolatedObstruction (s : SgnVec) : Prop :=
  ∃ (U : Drawing) (A : Chart U), Oriented A ∧ signs (read A) = s ∧ Minimum (read A) ∧
    ∃ (t : Triple) (ht : t.Valid), Free (read A) t ∧
      (read A).crossOrder t.a t.b t.c = false ∧
      Nonempty (Neighborhood A ht) ∧ IsEmpty (Site t A) ∧
      ∀ N : Neighborhood A ht, IsEmpty (Fit N.cuts N.R)

theorem isolated_alternative (sf : RelativeSchoenflies) {P : Pattern} (h : Drawn P) :
    SatWith (signs P) ∨ IsolatedObstruction (signs P) := by
  obtain ⟨Q,real,s,minQ⟩ := minimum_exists h
  by_cases normal : Normal Q
  · exact .inl (s ▸ real.sat normal)
  rw [normal_iff_sink,isR3Sink,not_not] at normal
  obtain ⟨_,t,ht,free,bad,rfl⟩ := normal
  obtain ⟨U,A,pole,m⟩ := real
  obtain ⟨B,first,same,neigh⟩ := neighborhood_of_free sf pole ht (m.free ht free)
  have minB := same.minimum (m.minimum minQ)
  have f := same.free ht (m.free ht free)
  have wrong := ((m.order t.a t.b t.c ht.2.2.1 ht.2.2.2.1 ht.2.1.ne).trans
    (same.order t.a t.b t.c ht.2.2.1 ht.2.2.2.1 ht.2.1.ne)).symm.trans bad
  have none := minB.no_site first ht f wrong
  have sg : signs (read B) = signs Q := congrArg bits (m.primary.trans same.primary).symm
  exact .inr ⟨U,B,first,sg.trans s,minB,t,ht,f,wrong,neigh,none,no_fit_of_no_site none⟩

def FitAtMinimum : Prop :=
  ∀ (U : Drawing) (A : Chart U), Oriented A → Minimum (read A) →
    ∀ (t : Triple) (ht : t.Valid), Free (read A) t →
    (read A).crossOrder t.a t.b t.c = false → Nonempty (Neighborhood A ht) → CanFit A ht

theorem same_signs_of_minimum (sf : RelativeSchoenflies) (fits : FitAtMinimum)
    {P : Pattern} (h : Drawn P) : SatWith (signs P) := by
  rcases isolated_alternative sf h with sat | ⟨V,B,pole,_,mn,tri,ok,f,bad,N,_,stuck⟩
  · exact sat
  obtain ⟨D,⟨F⟩⟩ := fits V B pole mn tri ok f bad N
  exact ((stuck D).false F).elim

theorem sat_of_minimum (sf : RelativeSchoenflies) (fits : FitAtMinimum) (U : Drawing) :
    ∃ a, fullPrefix.eval a = true := by
  obtain ⟨A,_,poles,_⟩ := Concrete.theta_k13 U
  obtain ⟨a,_,sat⟩ := same_signs_of_minimum sf fits
    (show Drawn (read A) from ⟨U,A,poles.1,Matches.refl _⟩)
  exact ⟨a,sat⟩

end Db666.R3
