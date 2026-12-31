module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville.Reproduce

/-! Finite differences via low-pass reproduction and derivative bounds. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville

open MeasureTheory Filter Topology
open scoped SchwartzMap FourierTransform

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℂ} {d : ℕ}

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma deriv_bound (k : 𝓢(E, ℂ)) (p : ℕ) :
    ∃ C : ℝ, ∀ x, (1 + ‖x‖)^p * ‖fderiv ℝ k x‖ ≤ C := by
  have h := k.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p, 1)) le_rfl le_rfl
  simp only [norm_iteratedFDeriv_one] at h
  exact ⟨_, h⟩

private lemma local_bound (k : 𝓢(E, ℂ)) (p : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, ∀ x y, y ∈ Metric.closedBall x r → ‖fderiv ℝ k y‖ ≤ C / (1 + ‖x‖)^p := by
  obtain ⟨C,h⟩ := deriv_bound k p
  refine ⟨(1+r)^p * C, fun x y hy ↦ ?_⟩
  rw [le_div_iff₀' (by positivity)]
  have hxy : 1 + ‖x‖ ≤ (1+r) * (1 + ‖y‖) := by
    rw [Metric.mem_closedBall, dist_comm] at hy
    have hu := dist_triangle x y 0
    simp only [dist_zero_right] at hu
    nlinarith [norm_nonneg y]
  calc
    _ ≤ ((1+r) * (1 + ‖y‖))^p * ‖fderiv ℝ k y‖ := by gcongr
    _ ≤ _ := by rw [mul_pow, mul_assoc]; gcongr; apply h

private lemma step_bound (k : 𝓢(E, ℂ)) (p : ℕ) (a : E) :
    ∃ C : ℝ, ∀ x, ∀ R : ℝ, 1 ≤ R →
      ‖k (x - R⁻¹ • a) - k x‖ ≤ C / R / (1 + ‖x‖)^p := by
  obtain ⟨C,h⟩ := local_bound k p _ (norm_nonneg a)
  refine ⟨C * ‖a‖, fun x R hR ↦ ?_⟩
  have he : ‖(x - R⁻¹ • a) - x‖ = ‖a‖ / R := by
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, norm_inv,
      Real.norm_of_nonneg (by linarith), inv_mul_eq_div]
  have hx := Metric.mem_closedBall_self (x := x) (norm_nonneg a)
  have hy : x - R⁻¹ • a ∈ Metric.closedBall x ‖a‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, he]
    exact div_le_self (norm_nonneg _) hR
  refine ((convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ ↦ k.differentiableAt) (h x) hx hy).trans ?_
  rw [he]
  exact le_of_eq (by ring)

end

@[expose] def diff (a : E) (f : E → ℂ) (t : E) := f (t + a) - f t

variable {k : 𝓢(E, ℂ)}

private lemma reproduce_diff (h : Reproduces k f) (hf : Growth f d) (a : E) :
    Reproduces k (diff a f) := by
  intro t R hR
  simp only [diff, sub_mul, add_right_comm t _ a]
  rw [integral_sub (hf.integrable' ..) (hf.integrable' ..), h _ _ hR, h _ _ hR]

private lemma diff_eq (h : Reproduces k f) (hf : Growth f d) (a t : E)
    (R : ℝ) (hR : 0 < R) :
    diff a f t = ∫ x, f (t + R • x) * (k (x - R⁻¹ • a) - k x) := by
  unfold diff
  rw [← h (t + a) R hR, ← h t R hR,
    ← integral_sub_right_eq_self (fun x ↦ f (t+a + R • x) * k x) (R⁻¹ • a),
    ← integral_sub ((hf.integrable' ..).comp_sub_right _) (hf.integrable' ..)]
  congr 1
  ext x
  rw [mul_sub, smul_sub, smul_inv_smul₀ hR.ne']
  rw [show t+a + (R • x - a) = t + R • x by abel]

private lemma exists_weight :
    ∃ m : ℕ, Integrable (fun x : E ↦ ((1 + ‖x‖)^m)⁻¹) := by
  obtain ⟨m,hm⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := (volume : Measure E))
  exact ⟨m, by simpa only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast] using hm⟩

private lemma diff_bound (h : Reproduces k f) (hf : Growth f d) (a : E) :
    ∃ C : ℝ, ∀ t, ∀ R : ℝ, 1 + ‖t‖ ≤ R → ‖diff a f t‖ ≤ C * R^d / R := by
  obtain ⟨m,hm⟩ := exists_weight (E := E)
  obtain ⟨B,hB⟩ := step_bound k (d+m) a
  obtain ⟨A,hA,hf'⟩ := hf.bound'
  refine ⟨A * B * ∫ x : E, ((1 + ‖x‖)^m)⁻¹, fun t R ht ↦ ?_⟩
  have hR : 1 ≤ R := (le_add_of_nonneg_right (norm_nonneg _)).trans ht
  have hr := zero_lt_one.trans_le hR
  rw [diff_eq h hf a t R hr]
  calc
    _ ≤ ∫ x : E, (A * B * R^d / R) * ((1 + ‖x‖)^m)⁻¹ := by
      apply norm_integral_le_of_norm_le (hm.const_mul _)
      exact Eventually.of_forall fun x ↦ calc
        _ = ‖f (t + R • x)‖ * ‖k (x - R⁻¹ • a) - k x‖ := norm_mul ..
        _ ≤ (A * R^d * (1 + ‖x‖)^d) * (B / R / (1 + ‖x‖)^(d+m)) :=
          mul_le_mul (hf' _ _ _ ht (by rw [Real.norm_of_nonneg hr.le]) _) (hB _ _ hR)
            (norm_nonneg _) (by positivity)
        _ = _ := by rw [pow_add]; field_simp
    _ = _ := by rw [integral_const_mul]; ring

private lemma decrease (h : Reproduces k f) (hf : Growth f (d+1)) (a : E) :
    Growth (diff a f) d := by
  obtain ⟨C,hC⟩ := diff_bound h hf a
  refine ⟨(hf.cont.comp' (continuous_id'.add continuous_const)).sub hf.cont,
    max C 0, le_max_right .., fun t ↦ (hC t _ le_rfl).trans ?_⟩
  rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)

private lemma vanish (h : Reproduces k f) (hf : Growth f d) (a : E) :
    (diff a)^[d+1] f = 0 := by
  induction d generalizing f with
  | zero =>
    obtain ⟨C,hC⟩ := diff_bound h hf a
    simp only [pow_zero, mul_one] at hC
    funext t
    have hl : Tendsto (fun R ↦ C / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    exact norm_le_zero_iff.mp (ge_of_tendsto hl ((eventually_ge_atTop _).mono (hC t)))
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact ih (reproduce_diff h hf a) (decrease h hf a)

lemma Focus.vanish (h : Focus f) (hf : Growth f d) (a : E) :
    (diff a)^[d+1] f = 0 := by
  obtain ⟨k,hk⟩ := h.reproduces hf
  exact Liouville.vanish hk hf a

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville
