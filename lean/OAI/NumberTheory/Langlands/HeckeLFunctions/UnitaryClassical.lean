module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.EarlyClassical
import OAI.NumberTheory.Langlands.HeckeLFunctions.UnitaryGRHClosure
import OAI.NumberTheory.Langlands.GlobalTateClosure

/-!
# Unitary GRH and classical RH
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Langlands

attribute [local instance] globalTate unitaryGRH

theorem openStrip_unitary {F : Type} [Field F] [NumberField F] (χ : HeckeChar F)
    (hχ : χ.IsUnitary) : χ.OpenStrip := by
  exact UnitaryGRH.openStrip χ hχ

theorem riemannHypothesis_unitary : RiemannHypothesis := by
  exact UnitaryGRH.riemannHypothesis

end OAI.NumberTheory.Langlands.HeckeLFunctions
