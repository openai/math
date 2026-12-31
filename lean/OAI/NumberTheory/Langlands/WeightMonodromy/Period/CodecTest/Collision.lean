module

public import OAI.ArithmeticGeometry.Langlands.Codec.Digits

/-!
# Collision target for power tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

variable {E : Type} [Field E] [NumberField E]

namespace CodecTest

open ArithmeticGeometry.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  (c : Codec E K)

/-- Noninjectivity target, for a single coefficient `z`, from height `b` to
digits of full height `n` above cutoff `B`. -/
def Collision (b B n : ℕ) (z : integers K) : Prop :=
  ∀ h : B ≤ n, ¬Function.Injective (fun x : Word K b =>
    c.high h (Word.mk n z * c.shift n x))

open Filter

/-- Two choices of exponent, written uniformly as
`j = j₀ + k M t^100`, with base cutoff `b = t^100`. Here `r` is the
desired growth exponent in base `p`.

This simplifies rounding and other scale bookkeeping. Within this profile
`M = 0` gives recovery near a fixed exponent, and `j₀ = 0` gives large exponents.
-/
def Profile (r : ℕ) (z : ℕ → integers K) : Prop :=
  ∀ M j₀ : ℕ, ∀ᶠ (N : ℕ) in atTop, ∀ᶠ (t : ℕ) in atTop,
    Collision c (t ^ 100) ((1 + Module.finrank ℚ E * r * M) * t ^ 100) (N * t ^ 100)
      (z (j₀ + absDegree K * M * t ^ 100))

end CodecTest

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
