module

public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.FrobeniusFunction.Translates
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.GeoTate
public import OAI.NumberTheory.Langlands.WDSize
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Smooth prime bound (statement)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open Filter
open scoped ContDiff

/-- thm:smooth a=0 (derivatives X^o(1)). -/
def Smooth : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (f : AbsGal ℚ → QpBar p),
    FrobeniusFunction f → (∀ j : ℕ, ⇑(cycloPow ℚ p j) ∉ translateSpan f) →
    ∀ (ι : AlgClosure ℚ →+* QpBar p) (E : IntermediateField ℚ (AlgClosure ℚ))
      (t : FinPlace ℚ → AlgClosure ℚ) (m : ℕ) (C β : ℝ),
      FiniteDimensional ℚ E → 0 < m → 0 ≤ β →
      (∀ᶠ v in cofinite, t v ∈ E ∧ f v.aFrob = ι (t v) ∧
        IsIntegral ℤ (m * t v) ∧ AllNormLe (t v) (C * (v.q : ℝ) ^ β)) →
      ∀ (R : ℝ) (φ : ℝ → ℝ → ℂ),
        (∀ᶠ X in atTop, ContDiff ℝ ∞ (φ X) ∧ Function.support (φ X) ⊆ Set.Icc (-R) R) →
        (∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ t,
          ‖iteratedDeriv j (φ X) t‖ ≤ X ^ ε) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ σ : AlgClosure ℚ →+* ℂ,
          ‖∑' v : FinPlace ℚ, ((Real.log v.q : ℂ) / v.q) * σ (t v) *
            φ X (Real.log (v.q / X))‖ ≤ X ^ (β - 1/2 + ε)

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
