module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Zeta
public import OAI.NumberTheory.Langlands.HeckeChar.OpenStrip
import OAI.NumberTheory.Langlands.HeckeChar.GlobalUnitary

/-!
# Corollaries for Hecke characters and the Riemann zeta function
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Langlands

open Langlands.HeckeChar

variable {F : Type} [Field F] [NumberField F]

theorem FiniteGRH.openStrip [GlobalTate] [FiniteGRH] (χ : HeckeChar F)
    (hχ : IsOfFinOrder χ) : OpenStrip χ :=
  OpenStrip.of_tate_GRH (isUnitary_of_isOfFinOrder _ hχ) (FiniteGRH.grh hχ)

theorem FiniteGRH.riemannHypothesis [FiniteGRH] : RiemannHypothesis :=
  riemannHypothesis_of_grh (FiniteGRH.grh .one)

theorem UnitaryGRH.openStrip [GlobalTate] [UnitaryGRH] (χ : HeckeChar F)
    (hχ : χ.IsUnitary) : OpenStrip χ :=
  OpenStrip.of_tate_GRH hχ (UnitaryGRH.grh hχ)

theorem UnitaryGRH.riemannHypothesis [UnitaryGRH] : RiemannHypothesis :=
  riemannHypothesis_of_grh (UnitaryGRH.grh (isUnitary_of_isOfFinOrder _ .one))

end OAI.NumberTheory.Langlands.HeckeLFunctions
