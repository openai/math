module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Signal
public import OAI.NumberTheory.Langlands.TranslatesDefs
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure

/-!
# Uniform estimate from fixed tests

P7 thm:D. Precise target statement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open Filter

/-- The fixed-test, fixed-frequency bound with arbitrary exponential loss. -/
def Premise (Φ : Set (ℝ → ℂ)) (α : ℝ) (a : FinPlace ℚ → ℂ) : Prop :=
  ∀ φ ∈ Φ, ∀ t, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
    ‖signal a φ t x‖ ≤ Real.exp ((α - 1 / 2 + ε) * x)

/-- Coefficients `a` of the prime sum, matching (outside finitely many exceptions)
a continuous class function with finite translate rank. -/
structure Data (α : ℝ) (a : FinPlace ℚ → ℂ)
    {E L : Type} [Field E] [Field L] [TopologicalSpace L]
    (q : E →+* L) (ι : E →+* ℂ) (c : AbsGal ℚ → L) : Prop where
  continuous : Continuous c
  central : ∀ g h, c (g * h) = c (h * g)
  finite : FiniteTranslates c
  ramified : (translateRep finite).FinitelyRamified
  growth : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ v : FinPlace ℚ in cofinite,
    ‖a v‖ ≤ C₀ * (v.q : ℝ) ^ α
  lift : ∃ m : ℕ, 0 < m ∧ ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ v : FinPlace ℚ in cofinite, ∃ z : E,
    IsIntegral ℤ ((m : E) * z) ∧ c v.aFrob = q z ∧ a v = ι z ∧
      ∀ τ : E →+* ℂ, Real.log (max 1 ‖τ z‖) ≤ H * (1 + Real.log v.q)

/-- Theorem thm:D, uniform in the test, scale, and frequency.
* The Gevrey family can be replaced with any smooth family with uniform bounds through first order
  (and one compact support interval). The premise is asked just on the chosen family.
* No need to record a numerical upper bound on translate rank or field degree. No need the
  sign or upper bound of `α`. Can have arbitrary coefficients at finitely many exceptions;
  in particular set them to zero to implement the omitted primes.
* Error sharpened by dropping fixed data factors ≥1. -/
def TheoremD : Prop :=
  ∀ (Φ : Set (ℝ → ℂ)) (α : ℝ) (a : FinPlace ℚ → ℂ)
    (E : Type) [Field E] [NumberField E] (w : FinPlace E) (ι : E →+* ℂ)
    (c : AbsGal ℚ → w.Comp),
  Family Φ → Data α a (algebraMap E w.Comp) ι c → Premise Φ α a → Error Φ (α - 1 / 2) (signal a)

/-- Variant with QpBar-valued c. -/
def DGeneral : Prop :=
  ∀ (Φ : Set (ℝ → ℂ)) (α : ℝ) (a : FinPlace ℚ → ℂ)
    (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [NumberField E]
    (q : E →+* QpBar p) (ι : E →+* ℂ)
    (c : AbsGal ℚ → QpBar p),
  Family Φ → Data α a q ι c → Premise Φ α a → Error Φ (α - 1 / 2) (signal a)

theorem norm_signal (a : FinPlace ℚ → ℂ) (φ : ℝ → ℂ) (t x : ℝ) :
    ‖signal a φ t x‖ =
      ‖∑' v : FinPlace ℚ, ((Real.log v.q / v.q : ℝ) : ℂ) *
        (v.q : ℂ) ^ (Complex.I * t) * φ (Real.log v.q - x) * a v‖ := by
  have hn : ‖Complex.exp ((Complex.I * t) * x)‖ = 1 := by simp [Complex.norm_exp]
  rw [← one_mul ‖signal a φ t x‖, ← hn, ← norm_mul, signal, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro v
  have hv : 0 < (v.q : ℝ) := (PNT.ideals ℚ).pos v
  have hv' : (v.q : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [Complex.cpow_def_of_ne_zero hv', Complex.ofReal_sub, mul_sub, Complex.exp_sub,
    mul_comm (Complex.log _), show Complex.log v.q = ((Real.log v.q : ℝ) : ℂ) by
      rw [Complex.ofReal_log hv.le, Complex.ofReal_natCast]]
  field_simp

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
