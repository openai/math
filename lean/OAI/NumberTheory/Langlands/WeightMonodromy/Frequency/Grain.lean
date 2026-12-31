module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Signal

/-!
An estimate on the cost of changing the test in the signal by a multiplier.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open MeasureTheory Filter Real
open Complex (I)

def logCost (t : ℝ) : ℝ := 1 + Real.log (2 + |t|)

lemma one_le_logCost (t : ℝ) : 1 ≤ logCost t := by
  unfold logCost
  linarith [log_nonneg (by linarith [abs_nonneg t] : 1 ≤ 2 + |t|)]

@[fun_prop]
lemma continuous_logCost : Continuous logCost := by
  unfold logCost
  fun_prop (disch := intro; positivity)

lemma logCost_shift (t u : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    logCost (t - u * exp n) ≤ (1 + n) * logCost t * logCost u := by
  have e : log (2 + |t - u * exp n|) ≤ log ((2 + |t|) * ((2 + |u|) * exp n)) := by
    apply log_le_log (by positivity)
    have h := abs_sub (t) (u * exp n)
    rw [abs_mul, abs_of_pos (exp_pos n)] at h
    have h₀ := abs_nonneg t
    have h₁ := abs_nonneg u
    nlinarith [one_le_exp hn, mul_nonneg (mul_nonneg h₀ h₁) (exp_pos n).le]
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp] at e
  unfold logCost
  have ht := log_nonneg (by linarith [abs_nonneg t] : 1 ≤ 2 + |t|)
  have hu := log_nonneg (by linarith [abs_nonneg u] : 1 ≤ 2 + |u|)
  nlinarith [mul_nonneg hn (mul_nonneg ht hu)]

def osc (t : ℝ) := Complex.exp (I * t)

lemma osc_norm (t : ℝ) : ‖osc t‖ = 1 := by simp [osc, Complex.norm_exp]
lemma osc_add (t v : ℝ) : osc (t+v) = osc t * osc v := by
  simp [osc, mul_add, Complex.exp_add]

/-- Integral representation with controlled cost. -/
def Toll (ψ : ℝ → ℂ) (C : ℝ) : Prop :=
  ∃ b : ℝ → ℂ, Continuous b ∧
    Integrable (fun u => ‖b u‖ * logCost u) ∧
    (∫ u, ‖b u‖ * logCost u) ≤ C ∧
    ∀ y, ψ y = ∫ u, b u * Complex.exp (I * ((-u*y : ℝ) : ℂ))

variable {ψ : ℝ → ℂ} {C : ℝ}

lemma Toll.nonneg (h : Toll ψ C) : 0 ≤ C := by
  obtain ⟨_, _, _, he, _⟩ := h
  refine le_trans (integral_nonneg fun u => ?_) he
  exact mul_nonneg (norm_nonneg _) (zero_le_one.trans (one_le_logCost _))

variable {ι : Type} {s : Finset ι} {w : ι → ℂ} {y : ι → ℝ} {M : ℝ}

lemma Toll.use (h : Toll ψ C) (hM : 0 ≤ M)
    (he : ∀ t, ‖∑ i ∈ s, w i * osc (t * y i)‖ ≤ M * logCost t)
    (z t : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    ‖∑ i ∈ s, w i * osc (t * y i) * ψ (exp n * (y i - z))‖ ≤
      (1 + n) * C * M * logCost t := by
  obtain ⟨b, hc, hi, hC, hb⟩ := h
  simp_rw [hb, ← integral_const_mul]
  rw [← integral_finsetSum]
  case hf =>
    intro i _
    apply Integrable.const_mul
    refine hi.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun u => ?_)
    · fun_prop
    · rw [norm_mul, Complex.norm_exp]
      simpa using le_mul_of_one_le_right (norm_nonneg (b u)) (one_le_logCost u)
  refine le_trans (norm_integral_le_of_norm_le
    (hi.mul_const ((1+n) * M * logCost t)) (ae_of_all _ fun u => ?_)) ?_
  · change ‖∑ i ∈ s, w i * osc (t * y i) * (b u * osc (-u * (exp n * (y i - z))))‖ ≤ _
    have e (i) : w i * osc (t * y i) * (b u * osc (-u * (exp n * (y i - z)))) =
        (w i * osc ((t - u * exp n) * y i)) * (b u * osc (u * exp n * z)) := by
      rw [mul_mul_mul_comm, ← osc_add,
        show t * y i + -u * (exp n * (y i - z)) =
          (t - u * exp n) * y i + u * exp n * z by ring, osc_add, mul_mul_mul_comm]
    simp_rw [e]
    rw [← Finset.sum_mul, norm_mul, norm_mul (b u), osc_norm, mul_one]
    have hz := (he (t - u * exp n)).trans
      (mul_le_mul_of_nonneg_left (logCost_shift t u hn) hM)
    exact (mul_le_mul_of_nonneg_right hz (norm_nonneg (b u))).trans (by ring_nf; rfl)
  · rw [integral_mul_const]
    have := one_le_logCost t
    exact (mul_le_mul_of_nonneg_right hC (by positivity)).trans (by ring_nf; rfl)

variable {φ : ℝ → ℂ}

def hits (x : ℝ) (v : FinPlace ℚ) : ℝ := log v.q - x

def row (a : FinPlace ℚ → ℂ) (φ : ℝ → ℂ) (x : ℝ) (v : FinPlace ℚ) : ℂ :=
  ((log v.q / v.q : ℝ) : ℂ) * φ (hits x v) * a v

lemma signal_sum_mul {R : ℝ} (h : ∀ u, φ u ≠ 0 → u ≤ R)
    (a : FinPlace ℚ → ℂ) (t x : ℝ) (ψ : ℝ → ℂ) :
    signal a (φ * ψ) t x =
      ∑ v ∈ (PNT.ideals ℚ).through (exp (x + R)),
        row a φ x v * osc (t * hits x v) * ψ (hits x v) := by
  unfold signal
  rw [tsum_eq_sum (s := (PNT.ideals ℚ).through (exp (x + R)))]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.mul_apply, osc, Complex.ofReal_mul, row, hits, ← mul_assoc I]
    ring
  intro v hv
  have h0 : φ (log v.q - x) = 0 := by
    by_contra ht
    apply hv
    rw [PNT.Size.mem_through, ← log_le_iff_le_exp ((PNT.ideals ℚ).pos v), PNT.ideals_q]
    linarith [h _ ht]
  rw [Pi.mul_apply, h0, zero_mul, mul_zero, zero_mul]

lemma signal_sum {R : ℝ} (h : ∀ u, φ u ≠ 0 → u ≤ R)
    (a : FinPlace ℚ → ℂ) (t x : ℝ) :
    signal a φ t x =
      ∑ v ∈ (PNT.ideals ℚ).through (exp (x + R)),
        row a φ x v * osc (t * hits x v) := by
  simpa using signal_sum_mul h a t x 1

lemma Toll.transfer {a : FinPlace ℚ → ℂ}
    (h : Toll ψ C) (hφ : HasCompactSupport φ)
    (x : ℝ) (hM : 0 ≤ M)
    (he : ∀ t, ‖signal a φ t x‖ ≤ M * logCost t) (t : ℝ) :
    ‖signal a (φ * ψ) t x‖ ≤ C * M * logCost t := by
  obtain ⟨R, hR⟩ := hφ.bddAbove
  have hu u (hne : φ u ≠ 0) : u ≤ R :=
    hR (subset_tsupport φ hne)
  simp_rw [signal_sum hu] at he
  rw [signal_sum_mul hu]
  simpa using h.use hM he 0 t le_rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
