module

public import OAI.Probability.Langlands.Call

/-!
# Adjoining boundary conditions to `CallSecants` gives actual calls

This handles a finite measure **not** assumed to have finite first moment.
We apply the secant integral identity to truncated calls to prove integrability.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OAI.Probability.Langlands.CallSecants

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ} {d : ℝ}

lemma sub_eq_hinge (h : CallSecants μ f) (a b : ℝ) :
    f a - f b = ∫ x, max (x-a) 0 - max (x-b) 0 ∂μ := by
  let g (t : ℝ) := ∫ x, max (x-t) 0 - max (x-b) 0 ∂μ
  have hg : CallSecants μ g := by
    apply of_sub_eq
    intro s t
    unfold g
    rw [← integral_sub (integrable_hinge_sub μ s b) (integrable_hinge_sub μ t b)]
    simp only [sub_sub_sub_cancel_right]
  rw [h.sub_eq_integral, ← hg.sub_eq_integral]
  simp [g]

lemma integral_min_abs (h : CallSecants μ f) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, min |x| t ∂μ) = 2 * f 0 - f t - (f (-t) + μ.real univ * (-t)) := by
  calc
    _ = ∫ x, (max (x-0) 0 - max (x-t) 0) + (max (x-0) 0 - max (x - -t) 0) + t ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp
      grind
    _ = _ := by
      have h₁ := integrable_hinge_sub μ 0 t
      have h₂ := integrable_hinge_sub μ 0 (-t)
      have h₃ := h₁.add h₂
      simp only [Pi.add_def] at h₃
      rw [integral_add h₃ (integrable_const t), integral_add h₁ h₂,
        ← h.sub_eq_hinge, ← h.sub_eq_hinge, integral_const, smul_eq_mul]
      ring

lemma integrable (h : CallSecants μ f) (ht : Tendsto f atTop (𝓝 0))
    (hb : Tendsto (fun t ↦ f t + μ.real univ * t) atBot (𝓝 d)) : Integrable id μ := by
  let G (n : ℕ) (x : ℝ) := min |x| (n : ℝ)
  have gn (n x) : ‖G n x‖ = G n x :=
    (Real.norm_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n)))
  have gi (n) : Integrable (G n) μ := by
    apply (integrable_const (n : ℝ)).mono' (by unfold G; fun_prop)
    exact .of_forall fun x ↦ (gn n x).trans_le (min_le_right ..)
  have top : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply (integrable_norm_iff (by fun_prop)).mp
  apply integrable_of_tendsto _ (fun n ↦ (gi n).1)
  · have lim : Tendsto (fun n ↦ ∫⁻ x, ‖G n x‖ₑ ∂μ) atTop
        (𝓝 (ENNReal.ofReal (2 * f 0 - 0 - d))) := by
      have bot := tendsto_neg_atTop_atBot.comp top
      refine (ENNReal.tendsto_ofReal
        (((ht.comp top).const_sub (2*f 0)).sub (hb.comp bot))).congr ?_
      intro n
      rw [← ofReal_integral_norm_eq_lintegral_enorm (gi n)]
      simp only [gn]
      exact congrArg _ (h.integral_min_abs (Nat.cast_nonneg n)).symm
    rw [lim.liminf_eq]
    exact ENNReal.ofReal_ne_top
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [top.eventually (eventually_ge_atTop |x|)] with n hn
    exact (min_eq_left hn).symm

/-- Reconstruction from slopes and asymptotics. -/
theorem represent (h : CallSecants μ f) (ht : Tendsto f atTop (𝓝 0))
    (hb : Tendsto (fun t ↦ f t + μ.real univ * t) atBot (𝓝 d)) :
    Integrable id μ ∧ (∫ x, x ∂μ) = d ∧ callPayoff μ = f := by
  have hi := h.integrable ht hb
  have hc : callPayoff μ = f := by
    funext t
    rw [← sub_zero (callPayoff μ t), ← sub_zero (f t)]
    apply tendsto_nhds_unique_of_eventuallyEq ((tendsto_callPayoff_atTop hi).const_sub _)
      (ht.const_sub _)
    exact .of_forall fun s ↦ ((callSecants_callPayoff hi).sub_eq_integral t s).trans
      (h.sub_eq_integral t s).symm
  rw [← hc] at hb
  exact ⟨hi, tendsto_nhds_unique (tendsto_callPayoff_add_atBot hi) hb, hc⟩

end OAI.Probability.Langlands.CallSecants
