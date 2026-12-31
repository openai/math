module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Inn

/-!
# Gate reserve for itinerary travel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

/-- The tests of one latch that need to be transmitted:
* which homes are safe (unexpanded, up to iso)
* and the task risk (dressed missed rank).
This package simplifies changes of dress/gauge. -/
structure GateStock (X : Dial) where
  home : Set X.C.Obj
  risk : ℍ → X.C.Obj → ℝ → ℝ

namespace GateStock

variable {X : Dial}

def Has (S : GateStock X) (z : ℍ) (b k η : ℝ) : Prop :=
  ∃ g : Gate X, g.Fits z η ∧
    (∀ w, w.im ≤ 1 → |w.re| ≤ b → ∀ v p, S.risk w v p ≤ k * g.fee v) ∧
    g.Tiny (Homes S.home) η

/-- Home up to isomorphism. -/
def Parked (S : GateStock X) (v : X.C.Obj) : Prop :=
  ∃ u ∈ S.home, Nonempty (v ≅ u)

/-- The stock of a single (bare) task. -/
def task (home : Set X.C.Obj)
    {T U : X.C.Obj ⥤ X.C.Obj} (β : T ⟶ U) (r : ℝ) : GateStock X where
  home := home
  risk w v p := r * miss (X.price w) p (β.app v)

theorem task_has (home : Set X.C.Obj)
    {T U : X.C.Obj ⥤ X.C.Obj} (β : T ⟶ U) (r : ℝ) (z b k η) :
    (task home β r).Has z b k η ↔
      (Homes home).Latches β z b r k η :=
  Iff.rfl

end GateStock

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
