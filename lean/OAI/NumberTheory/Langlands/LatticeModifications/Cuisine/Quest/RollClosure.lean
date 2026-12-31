module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.AnnualProof
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.EarnClose
import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.AirClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.PressLawClosure

/-!
# Quest closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

theorem rollLaw [Serre.Available.{0}] : RollLaw := by
  have h₁ := Teller.Close.earn
  have h₂ := Primetime.deltaCI
  have h₃ := Sleeve.pressLaw
  refine ⟨fun active enough cast => roll_ground ?_ active enough cast⟩
  intro j e v s w
  exact Sleeve.PressLaw.coupon w

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
