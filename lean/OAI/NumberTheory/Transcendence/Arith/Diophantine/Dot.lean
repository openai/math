module

public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Transfer

/-!
# Diophantine estimates: linear forms
-/

namespace OAI.NumberTheory.Transcendence.Arith
open MvPolynomial

variable {ι : Type*} [Fintype ι]
variable {K : Type*} [NormedField K] [Algebra ℤ K]

private theorem lin (x : ι → K) (v : ι → ℤ) :
    ∃ f : MvPolynomial ι ℤ, f.totalDegree ≤ 1 ∧ (∀ m, ‖f.coeff m‖ ≤ ‖v‖) ∧
      aeval x f = x ⬝ᵥ (fun i => (v i : K)) := by
  classical
  refine ⟨∑ i, C (v i) * X i, ?_, ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun _ _ => (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, totalDegree_X, zero_add]
  · intro m
    simp only [coeff_sum, coeff_C_mul, coeff_X]
    by_cases h : ∃ i, Finsupp.single i 1 = m
    · obtain ⟨i, rfl⟩ := h
      have hm (j : ι) : Finsupp.single j (1:ℕ) = Finsupp.single i 1 ↔ j = i :=
        (Finsupp.single_left_injective one_ne_zero).eq_iff
      simpa [hm] using norm_le_pi_norm v i
    · push Not at h
      simp [h]
  · simp [dotProduct, mul_comm]

public theorem HasFiniteIntMeasure.dotProduct {x : ι → K} (hx : HasFiniteIntMeasure x) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 2 ≤ H → ∀ v : ι → ℤ, ‖v‖ ≤ H →
      x ⬝ᵥ (fun i => (v i : K)) ≠ 0 → H ^ (-C) ≤ ‖x ⬝ᵥ (fun i => (v i : K))‖ := by
  obtain ⟨C, hC, h⟩ := hx 1
  refine ⟨C, hC, fun H hH v hv => ?_⟩
  obtain ⟨f, hd, hc, he⟩ := lin x v
  rw [← he]
  exact h H hH f hd fun m => (hc m).trans hv

public theorem HasGrowingMeasure.dotProduct {x : ι → ℂ} (hx : HasGrowingMeasure x) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 2 ≤ J → ∀ v : ι → ℤ, ‖v‖ ≤ (2:ℝ)^J →
      x ⬝ᵥ (fun i => (v i : ℂ)) ≠ 0 →
      (2:ℝ)^(-((2:ℝ)^(J^C))) ≤ ‖x ⬝ᵥ (fun i => (v i : ℂ))‖ := by
  obtain ⟨C, hC, h⟩ := (hasGrowingMeasure_iff_pos x).mp hx
  refine ⟨C, hC, fun J hJ v hv => ?_⟩
  obtain ⟨f, hd, hc, he⟩ := lin x v
  rw [← he]
  exact h J hJ f (le_trans (by exact_mod_cast (hd.trans (by decide : 1 ≤ 2))) hJ)
    fun m => (hc m).trans hv

end OAI.NumberTheory.Transcendence.Arith
