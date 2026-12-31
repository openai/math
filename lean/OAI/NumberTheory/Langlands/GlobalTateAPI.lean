module

public import OAI.NumberTheory.Langlands.HeckeChar.Euler
public import OAI.NumberTheory.Langlands.HeckeChar.GlobalExponent
public import OAI.NumberTheory.Langlands.LocalChar.Epsilon
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.StdCharacter
public import OAI.NumberTheory.Langlands.MerUnits.Order

/-!
# Global Tate theory

API; assumption `[GlobalTate]` for consumers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands

namespace HeckeChar

variable {F : Type} [Field F] [NumberField F]
variable (χ : HeckeChar F)

/-- Product of local L-factors (continued), not including a conductor power. -/
def LStar : MerUnits := χ.euler.archFactor * χ.euler.L

/-- Product of local ε-factors for the standard character. -/
def epsilon : MerUnits :=
  ∏ᶠ v, (χ.localComponent v).epsilon (stdCharacter v.Comp)

/-- Root number (of norm one in the unitary case). -/
def rootNumber : ℂˣ :=
  ∏ᶠ v, (χ.localComponent v).rootNumber (stdCharacter v.Comp)

end HeckeChar

open Langlands.HeckeChar

class GlobalTate : Prop where
  continuation {F : Type} [Field F] [NumberField F] (χ : HeckeChar F) :
    χ.euler.HasContinuation
  quotOrderOne {F : Type} [Field F] [NumberField F] (χ : HeckeChar F) :
    χ.euler.completed.QuotOrderOne
  ord_negative {F : Type} [Field F] [NumberField F] (χ : HeckeChar F) (s : ℂ) :
    χ.euler.completed.ord s < 0 ↔ χ = normPow F (-s) ∨ χ = normPow F (1 - s)
  ord_bound {F : Type} [Field F] [NumberField F] (χ : HeckeChar F) (s : ℂ) :
    -1 ≤ χ.euler.completed.ord s
  ord_L_negative {F : Type} [Field F] [NumberField F] (χ : HeckeChar F) (s : ℂ) :
    χ.euler.L.ord s < 0 ↔ χ = normPow F (1 - s)
  ord_L_bound {F : Type} [Field F] [NumberField F] (χ : HeckeChar F) (s : ℂ) :
    -1 ≤ χ.euler.L.ord s
  LStar_FE {F : Type} [Field F] [NumberField F] (χ : HeckeChar F) :
    χ.LStar = χ.epsilon * χ⁻¹.LStar.reflect 1
  completed_FE {F : Type} [Field F] [NumberField F] (χ : HeckeChar F) :
    χ.euler.completed =
      MerUnits.const χ.rootNumber * χ⁻¹.euler.completed.reflect 1
  hasFE {F : Type} [Field F] [NumberField F] {χ : HeckeChar F} (hχ : χ.IsUnitary) :
    χ.euler.HasFE χ.rootNumber

end OAI.NumberTheory.Langlands
