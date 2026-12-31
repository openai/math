module

public import OAI.NumberTheory.Langlands.PNT.Over

/-!
The sharper estimate with the logarithmic root discriminant and log X
additively in the error, for weights over rational primes.
-/

namespace OAI.NumberTheory.Langlands.PNT
open Real Finset Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Combine estimates for individual elements. -/
public lemma theta_estimate_sum {ι G : Type} [Fintype G]
    {S : Size ι} {wt : G → ι → ℝ} {X d C : ℝ}
    (h : ∀ g, ‖S.theta (wt g) X - X * d‖ ≤ C)
    (φ : G → E) {w : ι → E} (he : ∀ i, w i = ∑ g, wt g i • φ g) :
    ‖S.theta w X - X • d • ∑ g, φ g‖ ≤ C * ∑ g, ‖φ g‖ := by
  have eq : S.theta w X = ∑ g, S.theta (wt g) X • φ g := by
    simp only [Size.theta, he, smul_sum, sum_smul, smul_smul, smul_eq_mul]
    rw [sum_comm]
  rw [eq, smul_smul, smul_sum, ← sum_sub_distrib, mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro g _
  rw [← sub_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (h g) (norm_nonneg _)

@[expose] public noncomputable def chebError (K : Type) [Field K] [NumberField K]
    (s : Finset Nat.Primes) (X : ℝ) : ℝ :=
  chebC * (√X * (1 + log X) * (logRD K + (1 + log X)) + s.card * log X)

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ K]
  {f : K →+* L} {s : Finset Nat.Primes} {A : Set (FinPlace L)}
  {l : FinPlace L → Gal(K/ℚ)}
  [SharpChebotarev]

public theorem OverLabels.theta (hl : OverLabels f s A l)
    (g : Gal(K/ℚ)) (X : ℝ) (hX : 1 ≤ X) :
    ‖(overPrimes L).theta (pointWeight A l g) X - X * (finrank ℚ K : ℝ)⁻¹‖ ≤
      chebError K s X := by
  rw [(grouping_primes _).theta, ← (grouping_rat _).theta]
  unfold chebError
  simpa using chebBound.theta (hl.model g) X hX

public theorem OverLabels.theta_test (hl : OverLabels f s A l)
    (φ : Gal(K/ℚ) → E) (X : ℝ) (hX : 1 ≤ X) :
    ‖(overPrimes L).theta (testWeight A l φ) X -
      X • (finrank ℚ K : ℝ)⁻¹ • ∑ g, φ g‖ ≤ chebError K s X * ∑ g, ‖φ g‖ :=
  theta_estimate_sum (fun g => hl.theta g X hX) φ (testWeight_eq A l φ)

end OAI.NumberTheory.Langlands.PNT
