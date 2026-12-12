module
public import Mathlib.NumberTheory.Padics.Complex

/-!
# Definition of the p-adic logarithm

The separate theory files prove existence and uniqueness for the defining property
(`OAI.NumberTheory.Transcendence.PadicLogarithms.LogCorrect`) and develop the API of the logarithm.
-/

@[expose] public section

noncomputable section

namespace PadicComplex

/-- Specification of the normalized p-adic logarithm: additive on nonzero products,
given by the usual series near 1, and killing p. Junk value 0 at 0. -/
structure IsLog (p : ℕ) {K : Type*} [NormedField K] (f : K → K) : Prop where
  at_zero : f 0 = 0
  mul {x y : K} : x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f p = 0
  series {x : K} : ‖x‖ < 1 →
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (n+1) / ((n : K) + 1)) (f (1+x))

/-- The normalized p-adic logarithm on `ℂ_[p]`. -/
def log {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  Classical.epsilon (IsLog p)

end PadicComplex

/-- The normalized p-adic logarithm on `ℚ_[p]`. -/
def Padic.log {p : ℕ} [Fact p.Prime] : ℚ_[p] → ℚ_[p] :=
  Classical.epsilon (PadicComplex.IsLog p)

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

/-- Both logarithms are uniquely characterized by their defining property. -/
def LogCorrect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (∀ f : ℂ_[p] → ℂ_[p], PadicComplex.IsLog p f ↔ f = PadicComplex.log) ∧
    (∀ f : ℚ_[p] → ℚ_[p], PadicComplex.IsLog p f ↔ f = Padic.log)

end OAI.NumberTheory.Transcendence.PadicLogarithms
