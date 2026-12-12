module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Normalization


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

/-- Cloud distance corresponding to unit signal distance at amplitude one
(replica count is `2^n`). -/
def uMac (k : ℝ) (n : ℕ) : ℝ := signal k n / √2

/-- Cloud distance corresponding to unit signal distance, at cap width T.
The paper's raw distances use replica normalization, i.e. they are cloud
values divided by `√(2^n)`. To convert cloud distances directly to signal
units, divide by `uSig`. -/
def uSig (k : ℝ) (n : ℕ) (T : ℝ) : ℝ := T * uMac k n

lemma uMac_pos {k : ℝ} (hk : 1 < k) (n : ℕ) : 0 < uMac k n :=
  div_pos (signal_pos hk n) (by positivity)

lemma uMac_sq {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    uMac k n ^ 2 = 2^n * k^2 * Real.log k / 2 := by
  rw [uMac, div_pow, Real.sq_sqrt (by norm_num), signal_sq hk]

lemma uSig_pos {k : ℝ} (hk : 1 < k) (n : ℕ) {T : ℝ} (hT : 0 < T) : 0 < uSig k n T :=
  mul_pos hT (uMac_pos hk n)

end OAI.NumberTheory.Transcendence.PeriodBounds
