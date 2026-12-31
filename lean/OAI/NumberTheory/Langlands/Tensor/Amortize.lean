module

public import OAI.NumberTheory.Langlands.Tensor.Product

/-! # Amortization -/

noncomputable section

public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.Tensor

theorem price_amortize {a b : WithBot ℝ} (r : ℕ → ℝ)
    (hr : Tendsto (fun n => r n / n) atTop (𝓝 0))
    (h : ∀ᶠ n : ℕ in atTop, ↑n * a ≤ ↑n * b + ↑(r n)) :
    a ≤ b := by
  have t : Tendsto (fun n => b + ↑(r n / n)) atTop (𝓝 b) := by
    simpa [Function.comp_def] using
      tendsto_const_nhds (x := b) |>.add ((WithBot.continuous_coe.tendsto _).comp hr)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds t
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  have k := mul_le_mul_of_nonneg_left hn (WithBot.coe_le_coe.mpr (inv_pos.mpr hp).le)
  rw [coe_mul_add, ← WithBot.coe_natCast, inv_mul_price hp.ne', inv_mul_price hp.ne',
      ← WithBot.coe_mul, ← div_eq_inv_mul] at k
  exact k

theorem price_amortize_const {a b : WithBot ℝ} (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → ↑n * a ≤ ↑n * b + ↑c) :
    a ≤ b :=
  price_amortize (fun _ => c)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    ((eventually_gt_atTop 0).mono h)

theorem price_amortize_log {a b : WithBot ℝ} (c : ℝ) (L : ℕ)
    (h : ∀ n : ℕ, 0 < n →
      ↑n * a ≤ ↑n * b + ↑(c * Real.log (↑n * ↑L + 1))) :
    a ≤ b := by
  apply price_amortize _ _ ((eventually_gt_atTop 0).mono h)
  rcases Nat.eq_zero_or_pos L with e | hL
  · subst L; simp
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  let f : ℕ → ℝ := fun n => ↑n * ↑L + 1
  have t : Tendsto f atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const' hp).atTop_add tendsto_const_nhds
  have s : Tendsto (fun n => Real.log (f n) / f n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp t
  have u := (s.mul ((tendsto_const_nhds (x := (L : ℝ))).add
    ((tendsto_const_nhds (x := 1)).div_atTop tendsto_natCast_atTop_atTop))).const_mul c
  rw [zero_mul,mul_zero] at u
  refine u.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp [f]
  have : 0 < (n:ℝ) * L + 1 := by positivity
  field_simp

end OAI.NumberTheory.Langlands.Tensor
