import R3Sphere

/-!
# Graph involution interchanging the two poles

All three paths have opposite orientations after the exchange. The
edge and vertex labels stay on their respective paths.
-/

namespace Db666.ThetaSym

open Theta2610Encoder

def revE : Edge → Edge :=
  ![1, 0, 7, 6, 5, 4, 3, 2, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8]

def revV : Fin 17 → Fin 17 :=
  ![1, 0, 2, 7, 6, 5, 4, 3, 16, 15, 14, 13, 12, 11, 10, 9, 8]

@[simp] theorem revE_revE : ∀ e, revE (revE e) = e := by decide

@[simp] theorem revV_revV : ∀ v, revV (revV v) = v := by decide

theorem revE_injective : Function.Injective revE :=
  Function.Involutive.injective revE_revE

theorem revV_injective : Function.Injective revV :=
  Function.Involutive.injective revV_revV

theorem rev_endpoints : ∀ e : Edge, theta2610SimpleGraph.endpoints (revE e) =
    (revV (theta2610SimpleGraph.endpoints e).2, revV (theta2610SimpleGraph.endpoints e).1) :=
  by unfold theta2610SimpleGraph; decide

theorem rev_mustCross : ∀ e f : Edge,
    theta2610SimpleGraph.mustCross (revE e) (revE f) =
      theta2610SimpleGraph.mustCross e f := by unfold theta2610SimpleGraph; decide

theorem rev_cross {e f : Edge} (h : R3.Cross e f) : R3.Cross (revE e) (revE f) :=
  (rev_mustCross e f).trans h

end Db666.ThetaSym
