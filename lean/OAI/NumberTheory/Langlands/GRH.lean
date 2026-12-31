module

public import OAI.NumberTheory.Langlands.HeckeChar.Euler
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs

/-!
# Hecke GRH
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands


/-- All zeros of the completion on the critical line. -/
structure EulerData.GRH {F : Type} [Field F] [NumberField F] (D : EulerData F) : Prop where
  continuation : D.HasContinuation
  zeros (s : ℂ) : 0 < D.completed.ord s → s.re = 1 / 2

/-- Hecke GRH, finite-order characters. -/
class HeckeLFunctions.FiniteGRH : Prop where
  grh {F : Type} [Field F] [NumberField F] {χ : HeckeChar F} (hχ : IsOfFinOrder χ) :
    χ.euler.GRH

/-- Hecke GRH. -/
class HeckeLFunctions.UnitaryGRH : Prop where
  grh {F : Type} [Field F] [NumberField F] {χ : HeckeChar F} (hχ : χ.IsUnitary) :
    χ.euler.GRH

end OAI.NumberTheory.Langlands
