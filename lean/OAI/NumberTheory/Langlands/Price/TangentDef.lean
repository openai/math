module

public import OAI.NumberTheory.Langlands.Price.MassDef
public import OAI.NumberTheory.Langlands.IsCharge
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The mass tangent
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open scoped Real

variable {C : TriCat} (P : Price C)

/-- A charge of finite operator norm with respect to a price. -/
structure BddCharge {E : Type*} [NormedAddCommGroup E] (W : C → E) : Prop where
  charge : IsCharge W
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ X, ‖W X‖ ≤ K * P.mass X

/-- Integrate the charge of unit-window pieces against the rotating
transverse direction. Its real part plays the role of a mass variation. -/
noncomputable def tangent (W : C → ℂ) (X : C) : ℂ :=
  -Complex.I * (π / 2) * ∫ p, ray (-p) * W (P.piece p (p+1) X)

end OAI.NumberTheory.Langlands.Price
