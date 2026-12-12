module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Normalization

/-!
# Unit step

Base thermal charge at cloud index `b` (so B=b+1). To keep the same price
at all replica numbers we work with all costs, steps and signals multiplied
by `√(replica number)`, compared with *p-adic Schanuel* §8 paper units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open PeriodBounds Filter Topology

def tick (b : ℕ) : ℝ := (√(b.succ : ℝ))⁻¹

theorem tick_pos (b : ℕ) : 0 < tick b := by
  unfold tick
  positivity

theorem tick_sq (b : ℕ) : tick b ^ 2 = (b.succ : ℝ)⁻¹ := by
  rw [tick, inv_pow, Real.sq_sqrt (by positivity)]

theorem tick_le_one (b : ℕ) : tick b ≤ 1 := by
  have : (1 : ℝ) ≤ (b.succ : ℝ) := by exact_mod_cast b.succ_pos
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr this)

theorem tick_tendsto : Tendsto tick atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

theorem one_le_signal {k : ℝ} (hk : 2 ≤ k) (n : ℕ) :
    1 ≤ 2 * (signal k n / k) := by
  have hp : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have hl : (2:ℝ)⁻¹ ≤ √(Real.log k) :=
    Real.le_sqrt_of_sq_le (le_trans
      (le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)))
      (Real.log_le_log (by norm_num) hk))
  rw [signal, mul_right_comm _ k, mul_div_cancel_right₀ _ hp.ne']
  have h : (2:ℝ)⁻¹ ≤ (√2)^n * √(Real.log k) :=
    hl.trans <| le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num)))
  linarith only [h]

theorem tick_le_signal {k : ℝ} (hk : 2 ≤ k) (n b : ℕ) :
    tick b ≤ 2 * (signal k n / k) :=
  (tick_le_one b).trans (one_le_signal hk n)

/-- Unit check against the paper-normalized `(n_* B)^{-1/2}`. -/
theorem tick_div_replica (n b : ℕ) :
    tick b / (√2)^n = (√((2:ℝ)^n * b.succ))⁻¹ := by
  have : √((2:ℝ)^n) = (√2)^n := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), pow_right_comm,
      Real.sq_sqrt (by norm_num)]
  rw [Real.sqrt_mul (by positivity), this, mul_inv_rev]
  exact div_eq_mul_inv ..

end OAI.NumberTheory.Transcendence.VolumeComparison
