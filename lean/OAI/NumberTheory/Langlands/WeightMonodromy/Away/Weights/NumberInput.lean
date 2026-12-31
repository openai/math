module

public import OAI.NumberTheory.Langlands.FRep.Recognized

/-!
# Two number theory inputs for the propagation argument
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open _root_.Filter

def NumberInput : Prop :=
  ∀ (E : IntermediateField ℚ (AlgClosure ℚ)) [FiniteDimensional ℚ E] [Normal ℚ E],
    -- No radicals of non-multiples at unramified primes.
    (∀ᶠ v : FinPlace ℚ in cofinite, ∀ x ∈ E, ∀ d n : ℕ, 0 < d →
      x ^ d = v.q ^ n → d ∣ n) ∧
    -- Unit phenomenon for conjugation Frobenius at a rational prime.
    -- Here U is an open set of Frobenius conditions (complex conjugation on E).
    (∃ M : ℕ, 0 < M ∧ ∃ U : Set (AbsGal ℚ), IsOpen U ∧ U.Nonempty ∧
      ∀ (v : FinPlace ℚ) (g : AbsGal ℚ), g * v.aFrob * g⁻¹ ∈ U →
      ∀ x ∈ E, HasAllNorm x 1 → (∃ k : ℕ, IsIntegral ℤ (x * v.q ^ k)) → x ^ M = 1)

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
