module

public import OAI.NumberTheory.Langlands.Price.Distance
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Polynomial families of prices
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Price

/-- The upper half-plane, as a set. -/
def uhp : Set ℂ := {z | 0 < z.im}

variable {C : TriCat.{0}}

/-- A continuous family with polynomial charge of degree at most `D`. -/
structure PolyOn (P : ℂ → Price C) (s : Set ℂ) (F : C → Polynomial ℂ) (D : ℕ) : Prop where
  continuousOn : ContinuousOn P s
  eval ⦃z⦄ : z ∈ s → ∀ X, (F X).eval z = (P z).Z X
  deg (X) : (F X).natDegree ≤ D

def IsPolyOn (P : ℂ → Price C) (s : Set ℂ) (D : ℕ) : Prop :=
  ∃ F, PolyOn P s F D

theorem PolyOn.isPolyOn {P : ℂ → Price C} {s F D} (h : PolyOn P s F D) : IsPolyOn P s D :=
  ⟨_, h⟩

/-- The initial estimate of P4 price:initial, disk form.
Stated directly for all objects with a mass bound on the RHS.
On narrow bands `|charge| ≈ mass`. -/
def Initial (P : ℂ → Price C) (J : ℝ) : Prop :=
  ∀ ⦃z : ℂ⦄, 0 < z.im → ∀ X,
    ‖2 * z.im * deriv (fun w => (P w).Z X) z + Complex.I * J * (P z).Z X‖ ≤ J * (P z).mass X

end OAI.NumberTheory.Langlands.Price
