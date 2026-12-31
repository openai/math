module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Pairing a polynomial-growth function with Schwartz kernels. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville

open MeasureTheory Filter Topology
open scoped SchwartzMap FourierTransform

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℂ} {d : ℕ}

structure Growth (f : E → ℂ) (d : ℕ) : Prop where
  cont : Continuous f
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖)^d

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Growth.bound' (hf : Growth f d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : E) (R B : ℝ), 1 + ‖t‖ ≤ B → ‖R‖ ≤ B →
    ∀ x, ‖f (t + R • x)‖ ≤ C * B^d * (1 + ‖x‖)^d := by
  obtain ⟨C,hC,h⟩ := hf.bound
  refine ⟨C,hC,fun t R B ht hr x ↦ (h _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  gcongr
  calc 1 + ‖t + R • x‖
    _ ≤ 1 + (‖t‖ + ‖R • x‖) := by gcongr; apply norm_add_le
    _ ≤ _ := by
      rw [norm_smul, ← add_assoc, mul_add, mul_one]; gcongr

private lemma weight (k : 𝓢(E, ℂ)) (d : ℕ) :
    Integrable (fun x ↦ (1 + ‖x‖)^d * ‖k x‖) := by
  refine (((k.integrable).norm.add (k.integrable_pow_mul volume d)).const_mul
    (2^(d-1))).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ (1 + ‖x‖)^d * ‖k x‖)]
  calc
    _ ≤ (2^(d-1) * ((1:ℝ)^d + ‖x‖^d)) * ‖k x‖ :=
      mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg _) d) (norm_nonneg _)
    _ = _ := by rw [one_pow]; ring

private lemma dom (hf : Growth f d) (t : E) (R : ℝ) (k : 𝓢(E, ℂ)) :
    ∃ g : E → ℝ, Integrable g ∧ ∀ r : ℝ, ‖r‖ ≤ R →
      ∀ x, ‖f (t + r • x) * k x‖ ≤ g x := by
  obtain ⟨C,-,h⟩ := hf.bound'
  let B := max (1 + ‖t‖) R
  refine ⟨_, (weight k d).const_mul (C * B^d), fun r hr x ↦ ?_⟩
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h t r B (le_max_left _ _) (le_max_of_le_right hr) x)
    (norm_nonneg _)

lemma Growth.integrable' (hf : Growth f d) (t : E) (R : ℝ) (k : 𝓢(E, ℂ)) :
    Integrable (fun x ↦ f (t + R • x) * k x) := by
  obtain ⟨g,hg,h⟩ := dom hf t ‖R‖ k
  have := hf.cont
  exact hg.mono' (by fun_prop) (Eventually.of_forall (h R le_rfl))

lemma Growth.integrable (hf : Growth f d) (t : E) (k : 𝓢(E, ℂ)) :
    Integrable (fun x ↦ f (t + x) * k x) := by
  simpa using hf.integrable' t 1 k

lemma Growth.limit (hf : Growth f d) (t : E) (k : 𝓢(E, ℂ)) :
    Tendsto (fun r : ℝ ↦ ∫ x, f (t + r • x) * k x)
      (𝓝 0) (𝓝 (f t * ∫ x, k x)) := by
  have := hf.cont
  obtain ⟨g,hg,h⟩ := dom hf t 1 k
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun r ↦ by fun_prop) ?_ hg (Eventually.of_forall fun x ↦ ?_)
  · filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) one_pos] with r hr
    exact Eventually.of_forall (h r (by simpa [Metric.mem_closedBall] using hr))
  · have hu : Continuous (fun r : ℝ ↦ f (t + r • x) * k x) := by fun_prop
    simpa using hu.tendsto 0

/-- Distributional Fourier pairing. -/
def Growth.pair (hf : Growth f d) (t : E) : 𝓢(E, ℂ) →ₗ[ℂ] ℂ where
  toFun φ := ∫ x, f (t + x) * 𝓕 φ x
  map_add' φ ψ := by
    simp only [FourierTransform.fourier_add, add_apply, mul_add]
    exact integral_add (hf.integrable ..) (hf.integrable ..)
  map_smul' r φ := by
    simp only [FourierTransform.fourier_smul, smul_apply, RingHom.id_apply,
      smul_eq_mul, mul_left_comm _ r]
    rw [integral_const_mul]

lemma Growth.pair_apply (hf : Growth f d) (t : E) (φ : 𝓢(E, ℂ)) :
    hf.pair t φ = ∫ x, f (t + x) * 𝓕 φ x := by rfl

/-- Fourier support in {0}, also for translates. -/
@[expose] def Focus (f : E → ℂ) : Prop :=
  ∀ φ : 𝓢(E, ℂ), HasCompactSupport φ → (⇑φ =ᶠ[𝓝 0] 0) →
    ∀ t, ∫ x, f (t + x) * 𝓕 φ x = 0

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville
