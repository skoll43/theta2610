import R3Minimum
import Theorems.JordanCurveTheorem.Proof

/-!
# The empty region of an unblocked triangle

This optional bridge uses the proof of the plane Jordan theorem from
TuriMath. The independent sphere layer remains buildable without it.
-/

namespace Db666.R3

open D2Geometry SphereReduction ContinuousCrossingOrder Theta2610Encoder

theorem jordan_separation : Separation := by
  intro γ ct per inj
  obtain ⟨W,Z,ow,oz,cw,cz,d,cov,_,_,_,fw,fz,_⟩ :=
    TuriMath.JordanCurveTheorem.statementB γ ct per inj
  exact ⟨W,Z,ow,oz,cw,cz,d,cov,fw,fz⟩

theorem free_triangle_face {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
    {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
    {sg : Edge → Edge → Bool} {hs : ∀ e x, Cross e x → sg e x = !(sg x e)}
    (A : PlaneFamily P) (ex : ExactArcs T) {t : Triple} (ht : t.Valid)
    (h : Free (P.toCrossingPattern sg hs) t) :
    ∃ W Z, EmptySide A ht W Z :=
  empty_side A jordan_separation ex ht h

theorem concrete_face {U : Drawing} (A : Chart U) {t : Triple}
    (ht : t.Valid) (h : Free (read A) t) : ∃ W Z, EmptySide A ht W Z :=
  free_triangle_face A (Concrete.exactArcs U) ht h

/-- No existence of replacements is used in this alternative. -/
theorem concrete_alternative {U : Drawing} (A : Chart U) (pole : Oriented A) :
    SatWith (signs (read A)) ∨ Obstruction (signs (read A)) :=
  minimum_alternative jordan_separation ⟨U,A,pole,Matches.refl _⟩

theorem sat_or_obstruction (U : Drawing) :
    (∃ a, fullPrefix.eval a = true) ∨ ∃ s, Obstruction s := by
  obtain ⟨A,_,poles,_⟩ := Concrete.theta_k13 U
  rcases concrete_alternative A poles.1 with ⟨g,_,ok⟩ | h
  · exact .inl ⟨g,ok⟩
  · exact .inr ⟨_,h⟩

theorem sat_of_face_move (face : FaceMove) (U : Drawing) :
    ∃ a, fullPrefix.eval a = true :=
  sat_of_move (local_of_face jordan_separation face) U

theorem sat_of_patches (patches : PatchExists) (U : Drawing) :
    ∃ a, fullPrefix.eval a = true :=
  sat_of_face_move (face_move_of_patches patches) U

theorem checked_face (db : FastClauseDB) (rest : CNF) (F : SgnVec → Prop)
    (ok : R3.layout db rest = true) (leaves : Leaves db)
    (face : FaceMove) (choose : Selects fun a => F (bits a))
    (tail : ∀ a, F (bits a) → ∃ b, KSignedSum.Agrees 1939 a b ∧ rest.eval b = true) :
    ¬ Nonempty Drawing :=
  checked db rest F ok leaves (local_of_face jordan_separation face) choose tail

end Db666.R3

#print axioms TuriMath.JordanCurveTheorem.statementB
#print axioms Db666.R3.jordan_separation
#print axioms Db666.R3.free_triangle_face
#print axioms Db666.R3.concrete_face
#print axioms Db666.R3.concrete_alternative
#print axioms Db666.R3.sat_or_obstruction
#print axioms Db666.R3.sat_of_patches
#print axioms Db666.R3.sat_of_face_move
#print axioms Db666.R3.checked_face
