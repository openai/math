module

public import OAI.NumberTheory.RankCircuits.Analytic.RMS
public import OAI.NumberTheory.RankCircuits.Analytic.Shuffle
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Volume of RMS-bounded sets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HR

open Real MeasureTheory

variable {I : Type*} [Fintype I]

/-- Per-coordinate Gaussian log-volume at unit RMS. -/
def gaussianVol := (1 + log (2*π))/2

private theorem log_factorial_upper {n : ℕ} (hn : 0 < n) :
    log n.factorial ≤ n * (log n - 1) + log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Real.log_mul (by positivity) (by positivity)]
    have h := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    field_simp at h
    linarith

private theorem log_factorial_lower {n : ℕ} (hn : 0 < n) :
    n * (log n - 1) ≤ log n.factorial := by
  have h := Real.log_le_log (by positivity)
    (Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h
  linarith

private theorem vol_even [Nonempty I] {n : ℕ} (hn : Fintype.card I = 2*n)
    {r : ℝ} (hr : 0 < r) :
    volume {x : I → ℝ | RMS x r} =
      ENNReal.ofReal (exp (Fintype.card I * (log r + gaussianVol) +
        (n * (log n - 1) - log n.factorial))) := by
  have e : {x : I → ℝ | RMS x r} = WithLp.toLp 2 ⁻¹'
      Metric.closedBall (0 : EuclideanSpace ℝ I) (√(Fintype.card I)*r) := by
    ext
    simp [RMS.iff_norm hr.le]
  have hd : Module.finrank ℝ (EuclideanSpace ℝ I) = 2*n := by simp [hn]
  have hn' : 0 < n := by have := Fintype.card_pos (α := I); omega
  rw [e, (PiLp.volume_preserving_toLp I).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    InnerProductSpace.volume_closedBall_of_dim_even hd, hd, hn,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  apply Real.log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (exp_pos _)
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) hr.ne', Real.log_sqrt (by positivity)]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), gaussianVol,
    Real.log_mul (by positivity) (by positivity)]
  ring

theorem rms_volume_lower [Nonempty I] {n : ℕ} (hn : Fintype.card I = 2*n)
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (exp (Fintype.card I * (log r + gaussianVol) - (log n + 1))) ≤
      volume {x : I → ℝ | RMS x r} := by
  rw [vol_even hn hr]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have : 0 < n := by have := Fintype.card_pos (α := I); omega
  linarith [log_factorial_upper this]

theorem rms_volume_upper [Nonempty I] {r : ℝ} (hr : 0 < r) :
    volume {x : I → ℝ | RMS x r} ≤
      ENNReal.ofReal (exp (Fintype.card I * (log r + gaussianVol))) := by
  suffices (volume {x : I → ℝ | RMS x r}) ^ 2 ≤
      (ENNReal.ofReal (exp (Fintype.card I * (log r + gaussianVol)))) ^ 2 by
    exact (ENNReal.pow_right_strictMono (by decide : 2 ≠ 0)).le_iff_le.mp this
  calc
    _ = volume (Set.univ.pi fun _ : Fin 2 ↦ {x : I → ℝ | RMS x r}) := by
      simp [volume_pi, Measure.pi_pi]
    _ ≤ volume {x : Fin 2 × I → ℝ | RMS x r} := by
      rw [← vol_uncurry]
      exact measure_mono fun x hx ↦ RMS.prod hr.le (fun i ↦ hx i trivial)
    _ ≤ _ := by
      have hn : Fintype.card (Fin 2 × I) = 2 * Fintype.card I := by simp
      rw [vol_even hn hr, hn, ← ENNReal.ofReal_pow (by positivity), ← Real.exp_nat_mul]
      apply ENNReal.ofReal_le_ofReal
      apply exp_le_exp.mpr
      push_cast
      rw [mul_assoc]
      exact add_le_of_nonpos_right (sub_nonpos.mpr (log_factorial_lower Fintype.card_pos))

/-- Good block size for RMS volume and pointwise bound. -/
def spanN (g : ℝ) : ℕ := 2 * ⌈(exp g)^2 / 4⌉₊

lemma spanN_pos (g : ℝ) : 0 < spanN g := by unfold spanN; positivity

lemma sqrt_spanN_le {g : ℝ} (hg : 10 ≤ g) : √(spanN g) ≤ exp g := by
  rw [Real.sqrt_le_iff]
  refine ⟨(exp_pos _).le, ?_⟩
  rw [spanN, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith [Real.add_one_le_exp g, Nat.ceil_lt_add_one (by positivity : 0 ≤ (exp g)^2 / 4)]

private theorem spanN_vol {g r : ℝ} (hg : 10 ≤ g) (hr : 0 < r) :
    ENNReal.ofReal (exp (spanN g * (log r + gaussianVol - 4 * exp (-g)))) ≤
      volume {x : Fin (spanN g) → ℝ | RMS x r} := by
  let n := ⌈(exp g)^2 / 4⌉₊
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  have : NeZero (spanN g) := ⟨(spanN_pos _).ne'⟩
  refine le_trans ?_ (rms_volume_lower (n := n) (Fintype.card_fin (spanN g)) hr)
  apply ENNReal.ofReal_le_ofReal
  rw [exp_le_exp, mul_sub, Fintype.card_fin]
  refine sub_le_sub_left ?_ _
  have hi := sqrt_spanN_le hg
  rw [Real.sqrt_le_iff, spanN, Nat.cast_mul, Nat.cast_ofNat] at hi
  have hl := Real.log_le_log hn (show (n : ℝ) ≤ (exp g)^2 by linarith [hi.2])
  rw [Real.log_pow, Real.log_exp, Nat.cast_ofNat] at hl
  calc
    _ ≤ 2 * exp g := by linarith [Real.add_one_le_exp g]
    _ = (2 * ((exp g)^2 / 4)) * (4 * exp (-g)) := by
      rw [Real.exp_neg]; field_simp
    _ ≤ _ := by
      rw [spanN, Nat.cast_mul, Nat.cast_ofNat]
      gcongr
      exact Nat.le_ceil _

theorem clipped_vol {g r : ℝ} (hg : 10 ≤ g) (hr : 0 < r)
    (hdvd : spanN g ∣ Fintype.card I) :
    ENNReal.ofReal (exp (Fintype.card I * (log r + gaussianVol - 4 * exp (-g)))) ≤
      volume {x : I → ℝ | RMS x r ∧ ∀ i, |x i| ≤ r * exp g} := by
  obtain ⟨m, hm⟩ := hdvd
  rw [mul_comm] at hm
  let e : Fin m × Fin (spanN g) ≃ I := Fintype.equivOfCardEq (by simp [hm])
  let s := Set.univ.pi fun _ : Fin m ↦ {x : Fin (spanN g) → ℝ | RMS x r}
  refine le_trans (b := volume s) ?_ ?_
  · rw [hm, Nat.cast_mul, mul_assoc, Real.exp_nat_mul,
      ENNReal.ofReal_pow (by positivity), volume_pi, Measure.pi_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ bot_le (spanN_vol hg hr) _
  · rw [← vol_curry e]
    refine measure_mono fun x hx ↦ ?_
    have hrms (i) : RMS (fun j ↦ x (e (i,j))) r := hx i trivial
    have h : RMS (fun ij ↦ x (e ij)) r := RMS.prod hr.le hrms
    refine ⟨by simpa using h.equiv e.symm, ?_⟩
    rintro k
    obtain ⟨⟨i,j⟩, rfl⟩ := e.surjective k
    refine ((hrms i).pointwise j).trans ?_
    rw [Fintype.card_fin, mul_comm r]
    gcongr
    exact sqrt_spanN_le hg

end OAI.NumberTheory.RankCircuits.HR
