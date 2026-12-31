module

public import OAI.NumberTheory.Langlands.PNT.OverTheta
import OAI.NumberTheory.Langlands.PNT.PrimeTrivial
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-!
For test functions bounded by one and fixed ramification set, cost is *linear*
in degree (`budget:chebotarev-lemma`).
-/

namespace OAI.NumberTheory.Langlands.PNT
open Real Finset Module

@[expose] public noncomputable def areaCost (s : Finset Nat.Primes) : ℝ :=
  chebC * (2 + (∑ p ∈ s, primes.L p) + s.card)

private lemma Lsum (s : Finset Nat.Primes) : 0 ≤ ∑ p ∈ s, primes.L p :=
  sum_nonneg fun p _ => (primes.L_pos p).le

public lemma one_le_areaCost (s : Finset Nat.Primes) : 1 ≤ areaCost s :=
  one_le_mul_of_one_le_of_one_le one_le_chebC (by linarith [Lsum s])

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ K]
  {f : K →+* L} {s : Finset Nat.Primes} {A : Set (FinPlace L)}
  {l : FinPlace L → Gal(K/ℚ)} {X : ℝ}

private lemma cost_small [DiscBound] (h : UnramifiedOutside K s)
    (hX : 1 ≤ X) (hd : (finrank ℚ K : ℝ) ≤ X) :
    chebError K s X ≤ areaCost s * (√X * (1 + log X)^2) := by
  have hs : 1 ≤ √X := one_le_sqrt.mpr hX
  have hx := log_nonneg hX
  have ha := Lsum s
  have hd' := Real.log_le_log (Nat.cast_pos.mpr Module.finrank_pos) hd
  have hr : logRD K ≤ log X + ∑ p ∈ s, primes.L p :=
    (DiscBound.upper h).trans (add_le_add_left hd' _)
  unfold areaCost chebError
  rw [mul_assoc chebC]
  apply mul_le_mul_of_nonneg_left _ chebC_pos.le
  rw [add_mul]
  apply add_le_add
  · calc
      _ ≤ √X * (1 + log X) * ((2 + (∑ p ∈ s, primes.L p)) * (1 + log X)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [hr, mul_nonneg ha hx]
      _ = _ := by ring
  · exact mul_le_mul_of_nonneg_left ((by nlinarith only [hx] : log X ≤ (1 + log X)^2).trans
      (le_mul_of_one_le_left (sq_nonneg _) hs)) (Nat.cast_nonneg _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {φ : Gal(K/ℚ) → E}

omit [NormedSpace ℝ E] in
private lemma norm_sum_le_degree (hφ : ∀ g, ‖φ g‖ ≤ 1) :
    ∑ g, ‖φ g‖ ≤ (finrank ℚ K : ℝ) := by
  rw [← IsGalois.card_aut_eq_finrank]
  simpa [Nat.card_eq_fintype_card] using sum_le_sum (s := univ) (fun g _ => hφ g)

private lemma trivial_test (hφ : ∀ g, ‖φ g‖ ≤ 1) (hX : 1 ≤ X) :
    ‖(overPrimes L).theta (testWeight A l φ) X -
      X • (finrank ℚ K : ℝ)⁻¹ • ∑ g, φ g‖ ≤ X * (1 + log X) := by
  have hx := zero_le_one.trans hX
  rw [(grouping_primes _).theta]
  apply (norm_sub_le ..).trans
  rw [mul_add, add_comm (X * 1)]
  apply add_le_add
  · apply norm_theta_primes_le _ hX
    intro p
    rw [← FinPlace.sum_weight_placesOver L p]
    apply (norm_sum_le ..).trans
    refine sum_le_sum fun v _ => ?_
    unfold testWeight
    have hv := v.toPlace.weight_pos.le
    split
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hv]
      exact mul_le_of_le_one_right hv (hφ _)
    · rwa [norm_zero]
  · have hd : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hx, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd)]
    apply mul_le_mul_of_nonneg_left _ hx
    rw [inv_mul_le_iff₀ hd, mul_one]
    exact (norm_sum_le ..).trans (norm_sum_le_degree hφ)

public theorem OverLabels.sharp_linear [SharpChebotarev]
    (hl : OverLabels f s A l) (hK : UnramifiedOutside K s) (hφ : ∀ g, ‖φ g‖ ≤ 1) :
    Sharp (overPrimes L) (testWeight A l φ) ((finrank ℚ K : ℝ)⁻¹ • ∑ g, φ g)
      (areaCost s * finrank ℚ K) := by
  intro X hX
  have hc := one_le_areaCost s
  rcases le_total (finrank ℚ K : ℝ) X with hd|hd
  · refine (hl.theta_test φ X hX).trans ?_
    exact (mul_le_mul (cost_small hK hX hd) (norm_sum_le_degree hφ)
      (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  · have hx := log_nonneg hX
    calc
      _ ≤ X * (1 + log X) := trivial_test hφ hX
      _ = 1 * X * 1 * (1 + log X) := by ring
      _ ≤ _ := by
        gcongr
        · exact one_le_sqrt.mpr hX
        · nlinarith only [hx]

end OAI.NumberTheory.Langlands.PNT
