module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.EarlyClassical
import OAI.NumberTheory.Langlands.HeckeLFunctions.FiniteGRHClosure
import OAI.NumberTheory.Langlands.GlobalTateClosure

/-!
# Finite GRH and classical RH
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

attribute [local instance] globalTate finiteGRH

theorem openStrip_finite {F : Type} [Field F] [NumberField F] (χ : HeckeChar F)
    (hχ : IsOfFinOrder χ) : χ.OpenStrip := by
  exact FiniteGRH.openStrip χ hχ

theorem riemannHypothesis_finite : RiemannHypothesis := by
  exact FiniteGRH.riemannHypothesis

end OAI.NumberTheory.Langlands.HeckeLFunctions
