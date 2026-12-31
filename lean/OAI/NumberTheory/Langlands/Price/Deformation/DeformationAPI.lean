module

public import OAI.NumberTheory.Langlands.Price.Distance
public import OAI.NumberTheory.Langlands.IsCharge
public import OAI.NumberTheory.Langlands.CompleteDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Deformation — statement

See P4 phase-measures, windows:deformation, and the continuation statement
following it. This combines them and makes the displacement quantitative.
We also package a sharp mass bound (which needs no completeness or existence
theorem).
-/

public section

namespace OAI.NumberTheory.Langlands.Price

class Deformation : Prop where
  exists_price {C : TriCat.{0}} (P : Price C) (W : C → ℂ) (ε : ℝ) :
    P.Complete → IsCharge W → 0 ≤ ε → ε < 1 → P.Error W ε →
    ∃ Q : Price C, Q.Complete ∧ Q.Z = W ∧ P.Disp Q (Real.arcsin ε / Real.pi)
  mass_lower {C : TriCat.{0}} {P Q : Price C} {ε : ℝ} :
    0 ≤ ε → P.Disp Q 1 → P.Error Q.Z ε → ∀ X, (1-ε) * P.mass X ≤ Q.mass X

end OAI.NumberTheory.Langlands.Price
