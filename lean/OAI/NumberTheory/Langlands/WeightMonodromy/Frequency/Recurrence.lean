module

public import OAI.NumberTheory.Langlands.PNT.Ideals
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.QpBar
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure

/-!
# Recurrence at a fixed prime

Target corresponding to thm:R.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open Filter

/-- Sharp growth of absolute values squared at exponent β, including a
limsup condition on the weighted window sums. That condition is written
as “limsup ≥” (so only needs the lower bound), unfolded without ever taking
a logarithm at zero. -/
structure Sharp (a : FinPlace ℚ → ℂ) (β : ℝ) : Prop where
  upper (b : ℝ) : β < b →
    ∀ᶠ v in cofinite, ‖a v‖ ^ 2 ≤ (v.q : ℝ) ^ b
  lower (b : ℝ) : b < β →
    ∃ᶠ T : ℝ in atTop,
      Real.exp (b * T) < (PNT.ideals ℚ).mass (fun v => ‖a v‖ ^ 2) (Set.Icc T (T+1))

namespace Recurrence

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E]

def Unram (c : AbsGal ℚ → QpBar ℓ) (v : FinPlace ℚ) : Prop :=
  ∀ i ∈ AbsGal.inertia v.Comp, ∀ g, c (g * v.loc.galMap i) = c g

structure Input (c : AbsGal ℚ → QpBar ℓ) (q : E →+* QpBar ℓ) (σ : E →+* ℂ)
    (a : FinPlace ℚ → ℂ) (β : ℝ) : Prop where
  continuous : Continuous c
  central : ∀ g h, c (g * h) = c (h * g)
  unram : ∀ᶠ v in cofinite, Unram c v
  /-- Fixed denominator; polynomial growth in each embedding. -/
  arithmetic : ∃ m : ℕ, 0 < m ∧ ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ v : FinPlace ℚ in cofinite, ∃ z : E,
    IsIntegral ℤ ((m : E) * z) ∧ c v.aFrob = q z ∧ a v = σ z ∧
      ∀ τ : E →+* ℂ, Real.log (max 1 ‖τ z‖) ≤ H * (1 + Real.log v.q)
  sharp : Sharp a β

end Recurrence

open Recurrence

def MonicR : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c : AbsGal ℚ → QpBar ℓ)
    (E : Type) [Field E] [NumberField E] (q : E →+* QpBar ℓ) (σ : E →+* ℂ)
    (a : FinPlace ℚ → ℂ) (β : ℝ),
    Input c q σ a β →
    ∀ (r : ℕ) (A B : AbsGal ℚ → Fin r → QpBar ℓ),
    (∀ g h, c (h * g⁻¹) = ∑ i, A h i * B g i) →
    ∀ v : FinPlace ℚ, Unram c v →
    ∀ Q : Polynomial ℤ, Q.Monic →
    (∀ i h, ∑ n ∈ Q.support, Q.coeff n * A (v.aFrob ^ n * h) i = 0) →
    ∃ z z' : ℂ, Q.aeval z = 0 ∧ Q.aeval z' = 0 ∧ z * z' = ((v.q : ℝ) ^ β : ℝ)

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
