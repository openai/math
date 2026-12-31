module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Listen
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Berth

/-!
# A berth corroborated by a sonar
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

variable {d : ℕ}

/-- The berth and sonar agree on evaluations up to display. -/
def Berth.Hears (X : Berth) (s : Sonar d X.dial) : Prop :=
  ∀ t, ∃ F : X.slot.Coef ⥤ s.C.Obj,
    X.slot.Q.Display s.base.P F ∧
    Nonempty (X.enter ⋙ (s.hear t).h ≅ X.slot.Γ t ⋙ F)

variable [PricingAPI]

/-- A berth with a sonar prepared for gate propagation. -/
structure Berth.Reporting (X : Berth) (s : Sonar d X.dial) : Prop where
  prices : X.TruePrice
  exact (t) : TriCat.Exact (X.slot.Γ t)
  hears : X.Hears s
  truePrice : s.TruePrice

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
