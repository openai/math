module

public import OAI.NumberTheory.Langlands.Tensor.Tariff

/-! # Operator costs: the complex test -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Tariff

variable {α β : Type}

theorem euclidean_sq (t : α → ℂ) : euclidean t ^ 2 = ∑ᶠ i, ‖t i‖ ^ 2 :=
  Real.sq_sqrt (finsum_nonneg fun _ => sq_nonneg _)

theorem euclidean_nonneg (t : α → ℂ) : 0 ≤ euclidean t := Real.sqrt_nonneg _

@[fun_prop]
theorem continuous_euclidean [Finite α] : Continuous (euclidean (α := α)) := by
  let := Fintype.ofFinite α
  unfold euclidean
  simp only [finsum_eq_sum_of_fintype]
  fun_prop

variable {K : Type} [Field K]

private theorem real_split [Finite α] (t u v : α → ℂ)
    (hu : ∀ i, u i = (t i).re) (hv : ∀ i, v i = (t i).im) :
    euclidean t ^ 2 = euclidean u ^ 2 + euclidean v ^ 2 := by
  let := Fintype.ofFinite α
  simp only [euclidean_sq, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib,
    hu, hv, Complex.sq_norm, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, add_zero]

private theorem pair_approx (σ : K →+* ℂ) (P : (α → ℂ) → Prop)
    (hp : IsClosed {t | P t}) (h : ∀ t, P (σ ∘ t)) (y : K) (t u : α → ℝ) :
    P (fun i => t i + (u i : ℂ) * σ y) := by
  have : CharZero K := (RingHom.charZero_iff σ.injective).mpr inferInstance
  have hd : DenseRange (fun f : α → ℚ => fun i => (f i : ℝ)) :=
    DenseRange.piMap (f := fun _ => Rat.cast) (fun _ => Rat.denseRange_cast)
  induction t using hd.induction_on with
  | hp => exact hp.preimage (f := fun t : α → ℝ => fun i => (t i : ℂ) + u i * σ y) (by fun_prop)
  | ih t =>
    induction u using hd.induction_on with
    | hp =>
      exact hp.preimage
        (f := fun u : α → ℝ => fun i => ((t i : ℝ) : ℂ) + (u i : ℂ) * σ y)
        (by fun_prop)
    | ih u =>
      simpa [Function.comp_def] using h (fun i => t i + u i * y)

theorem euclidean_test [Finite α] [Finite β] (σ : K →+* ℂ) (M : Matrix β α K)
    (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ t : α → K,
      euclidean (fun i => ∑ᶠ j, σ (M i j) * σ (t j)) ≤ a * euclidean (σ ∘ t))
    (t : α → ℂ) :
    euclidean (fun i => ∑ᶠ j, σ (M i j) * t j) ≤ a * euclidean t := by
  let := Fintype.ofFinite α
  simp only [finsum_eq_sum_of_fintype] at h ⊢
  let f := fun t : α → ℂ => fun i => ∑ j, σ (M i j) * t j
  let P := fun t => euclidean (f t) ≤ a * euclidean t
  have hpair := pair_approx σ P (isClosed_le (by unfold f; fun_prop) (by fun_prop)) h
  by_cases hσ : ∀ y, (σ y).im = 0
  · have hreal (r : α → ℝ) :
        euclidean (f (fun j => r j)) ^ 2 ≤ a ^ 2 * euclidean (fun j => r j) ^ 2 := by
      have hr : P (fun j => r j) := by simpa using hpair 0 r r
      rw [← mul_pow]
      exact pow_le_pow_left₀ (euclidean_nonneg _) hr _
    let u := fun j => ((t j).re : ℂ)
    let v := fun j => ((t j).im : ℂ)
    have hu (i) : f u i = (f t i).re := by
      apply Complex.ext <;> simp [f, u, hσ]
    have hv (i) : f v i = (f t i).im := by
      apply Complex.ext <;> simp [f, v, hσ]
    change euclidean (f t) ≤ _
    apply le_of_sq_le_sq _ (mul_nonneg ha (euclidean_nonneg _))
    rw [real_split _ _ _ hu hv, mul_pow,
      real_split t u v (fun _ => rfl) (fun _ => rfl), mul_add]
    exact add_le_add (hreal _) (hreal _)
  · push Not at hσ
    obtain ⟨y,hy⟩ := hσ
    let u := fun j => (t j).im / (σ y).im
    let v := fun j => (t j).re - u j * (σ y).re
    change P t
    have eq : t = fun j => (v j : ℂ) + (u j : ℂ) * σ y := by
      funext j
      apply Complex.ext
      · simp; exact (sub_add_cancel ..).symm
      · simp; exact (div_mul_cancel₀ _ hy).symm
    rw [eq]
    exact hpair y v u

end OAI.NumberTheory.Langlands.Tensor.Tariff
