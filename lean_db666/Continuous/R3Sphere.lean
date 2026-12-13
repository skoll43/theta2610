import K13Sphere
import R3Match
import R3Face

/-!
# From a local planar replacement to the representative used by SAT

There are two separate steps. Jordan separation supplies an empty side.
The remaining geometric obligation is a replacement on one such face,
with its effect expressed solely in terms of turns and crossing times.
-/

namespace Db666.R3

open Theta2610Encoder KSignedSum D2Geometry SphereReduction D2Plane ContinuousCrossingOrder

abbrev Chart (U : Drawing) := PlaneFamily (Concrete.parameters U)

variable {U V : Drawing} {P Q : Pattern} {t : Triple}

noncomputable def read (A : Chart U) : Pattern :=
  (Concrete.parameters U).toCrossingPattern (A.turnSign (Concrete.exactArcs U))
    (A.turnSign_antisymm (Concrete.exactArcs U) (Concrete.alternating A))

def Oriented (A : Chart U) : Prop :=
  (A.system (Concrete.exactArcs U)).PoleTurn false 0 0 2 8

theorem read_primary (A : Chart U) :
    primaryAssign (read A) = A.continuousPrimary (Concrete.exactArcs U) (Concrete.alternating A) :=
  rfl

theorem chart_order (A : Chart U) (e x y : Edge) :
    (read A).crossOrder e x y = true ↔
      (Concrete.parameters U).crossingTime e x < (Concrete.parameters U).crossingTime e y :=
  (Concrete.parameters U).crossOrder_eq_time _ _ e x y

/-- A single replacement changes exactly three unordered comparisons.
All measurements refer to the two actual charts. -/
structure Redrawn (t : Triple) (A : Chart U) (B : Chart V) : Prop where
  pole : Oriented B
  turns : ∀ e x : Edge, Cross e x →
    A.turnSign (Concrete.exactArcs U) e x = B.turnSign (Concrete.exactArcs V) e x
  order : ∀ e x y : Edge, Cross e x → Cross e y → x ≠ y →
    ((Concrete.parameters V).crossingTime e x < (Concrete.parameters V).crossingTime e y ↔
      if Affected t e x y then
        (Concrete.parameters U).crossingTime e y < (Concrete.parameters U).crossingTime e x
      else (Concrete.parameters U).crossingTime e x < (Concrete.parameters U).crossingTime e y)

theorem Redrawn.matches {A : Chart U} {B : Chart V} (r : Redrawn t A B)
    (ht : t.Valid) (free : Free (read A) t) : Matches (flip (read A) t ht) (read B) := by
  refine ⟨r.turns,?_⟩
  intro e x y hx hy xy
  rw [flip_order _ _ _ free _ _ _ hx hy, Bool.eq_iff_iff, chart_order B, r.order e x y hx hy xy]
  split
  · rw [← (read A).crossOrder_swap e y x hy hx xy.symm, chart_order]
  · exact chart_order ..

/-- Local geometric task, with an isolated face provided. The caller
can choose the chart of the replacement drawing independently. -/
def FaceMove : Prop :=
  ∀ (U : Drawing) (A : Chart U), Oriented A → ∀ (t : Triple) (ht : t.Valid),
    Free (read A) t → (read A).crossOrder t.a t.b t.c = false →
    ∀ W Z : Set Plane, EmptySide A ht W Z → ∃ V : Drawing, ∃ B : Chart V, Redrawn t A B

def LocalMove : Prop :=
  ∀ (U : Drawing) (A : Chart U), Oriented A → ∀ t : Triple, t.Valid →
    Free (read A) t → (read A).crossOrder t.a t.b t.c = false →
    ∃ V : Drawing, ∃ B : Chart V, Redrawn t A B

theorem local_of_face (sep : Separation) (face : FaceMove) : LocalMove := by
  intro U A pole t ht free bad
  obtain ⟨W,Z,empty⟩ := empty_side A sep (Concrete.exactArcs U) ht free
  exact face U A pole t ht free bad W Z empty

def Drawn (P : Pattern) : Prop :=
  ∃ U : Drawing, ∃ A : Chart U, Oriented A ∧ Matches P (read A)

theorem Drawn.k13 (h : Drawn P) : K13.Model (primaryAssign P) := by
  obtain ⟨U,A,pole,m⟩ := h
  rw [m.primary, read_primary]
  exact (A.k13_of_first (Concrete.exactArcs U) (Concrete.alternating A) pole).2

theorem step_drawn (move : LocalMove) (P Q : Pattern) (h : Drawn P)
    (step : Step P Q) : Drawn Q := by
  obtain ⟨U,A,pole,m⟩ := h
  obtain ⟨t,ht,free,bad,rfl⟩ := step
  have bad' := (m.order t.a t.b t.c ht.2.2.1 ht.2.2.2.1 ht.2.1.ne).symm.trans bad
  obtain ⟨V,B,r⟩ := move U A pole t ht (m.free ht free) bad'
  refine ⟨V,B,r.pole,matches_iff.mpr ?_⟩
  have eq := (m.flip_match ht free).primary.trans (r.matches ht (m.free ht free)).primary
  exact fun i _ => (congrFun eq i).symm

/-- Any additional condition on the 132 signs can be kept throughout. -/
theorem representative (move : LocalMove) (h : Drawn P) :
    ∃ Q n, Moves P n Q ∧ n ≤ 508 ∧ signs Q = signs P ∧
      Drawn Q ∧ Normal Q ∧ Model (primaryAssign Q) := by
  obtain ⟨Q,n,m,b,norm,s⟩ := normalize P
  have real := m.invariant h (step_drawn move)
  exact ⟨Q,n,m,b,s,real,norm,extend real.k13 norm⟩

def bits (a : Assign) : SgnVec := fun i => a (i.val + 1)

def WithNormal (F : SgnVec → Prop) (a : Assign) : Prop :=
  F (bits a) ∧ ∀ r ∈ requests, r.Holds a

theorem select_normal (move : LocalMove) {F : SgnVec → Prop}
    (choose : Selects (fun a => F (bits a))) : Selects (WithNormal F) := by
  intro drawing
  obtain ⟨U,A,first,good⟩ := choose drawing
  have init : Drawn (read A) := ⟨U,A,first,Matches.refl _⟩
  obtain ⟨Q,_,_,_,same,⟨V,B,pole,matchQ⟩,norm,_⟩ := representative move init
  refine ⟨V,B,pole,?_⟩
  rw [← read_primary, ← matchQ.primary]
  exact ⟨show F (signs Q) from same.symm ▸ (show F (signs (read A)) from good),
    (requests_iff (fun _ _ => rfl)).mpr norm⟩

theorem sat_of_move (move : LocalMove) (U : Drawing) :
    ∃ a, fullPrefix.eval a = true := by
  obtain ⟨A,_,poles,_⟩ := Concrete.theta_k13 U
  have init : Drawn (read A) := ⟨U,A,poles.1,Matches.refl _⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,a,_,sat⟩ := representative move init
  exact ⟨a,sat⟩

/-- The only further primary selection needed here concerns signs.
The post-R3 suffix has its own independent auxiliary range. -/
theorem checked (db : FastClauseDB) (rest : CNF) (F : SgnVec → Prop)
    (ok : R3.layout db rest = true) (leaves : Leaves db)
    (move : LocalMove) (choose : Selects fun a => F (bits a))
    (tail : ∀ a, F (bits a) → ∃ b, Agrees 1939 a b ∧ rest.eval b = true) :
    ¬ Nonempty Drawing := by
  intro drawing
  obtain ⟨U,A,first,good,req⟩ := select_normal move choose drawing
  have pre : K13.Model (primaryAssign (read A)) :=
    (A.k13_of_first (Concrete.exactArcs U) (Concrete.alternating A) first).2
  have norm := (requests_iff (P := read A) (fun _ _ => rfl)).mp req
  obtain ⟨_,keep,sat⟩ := tail _ good
  obtain ⟨g,_,all⟩ := R3.join ok (extend pre norm) keep sat
  exact theta2610_293_cubes_global_unsat_fast db leaves g all

end Db666.R3
