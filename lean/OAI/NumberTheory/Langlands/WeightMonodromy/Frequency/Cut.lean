module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Grain
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Recovering the dyadic sharp prime interval

Fourier inversion with a smooth step placed in a gap between logarithms
of integers. For the Fourier bound we telescope across scales:
differences of steps on successive scales are dilates of one fixed test.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Cut

open Real
open scoped ContDiff

def step (y : ℝ) : ℂ := Real.smoothTransition (y - 5)

lemma step_zero {y : ℝ} (h : y ≤ 5) : step y = 0 := by
  simp [step, smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]

lemma step_one {y : ℝ} (h : 6 ≤ y) : step y = 1 := by
  simp [step, smoothTransition.one_of_one_le (by linarith : 1 ≤ y - 5)]

lemma step_smooth : ContDiff ℝ ∞ step :=
  Complex.ofRealCLM.contDiff.comp (smoothTransition.contDiff.comp (by fun_prop))

def tooth (y : ℝ) : ℂ := step (exp 1 * y) - step y

lemma tooth_smooth : ContDiff ℝ ∞ tooth :=
  (step_smooth.comp (by fun_prop)).sub step_smooth

lemma tooth_compact : HasCompactSupport tooth := by
  refine .of_support_subset_isCompact (isCompact_Icc (a := 0) (b := 6)) fun y hy => ⟨?_, ?_⟩
  · by_contra! he
    exact hy (by unfold tooth; rw [step_zero (by nlinarith [exp_pos 1]),
      step_zero (by linarith), sub_self])
  · by_contra! he
    exact hy (by unfold tooth; rw [step_one (by nlinarith [add_one_le_exp 1]),
      step_one (by linarith), sub_self])

variable {ι : Type} {s : Finset ι} {w : ι → ℂ} {y : ι → ℝ} {C M : ℝ}

lemma step_bound (h : Toll tooth C) (hy : ∀ i ∈ s, y i ≤ 2) (hM : 0 ≤ M)
    (he : ∀ t, ‖∑ i ∈ s, w i * osc (t * y i)‖ ≤ M * logCost t)
    {z : ℝ} (hz : -1 ≤ z) (t : ℝ) (n : ℕ) :
    ‖∑ i ∈ s, w i * osc (t * y i) * step (exp n * (y i - z))‖ ≤
      (n : ℝ)^2 * C * M * logCost t := by
  induction n with
  | zero =>
    rw [Finset.sum_eq_zero]
    · simp
    intro i hi
    rw [Nat.cast_zero, exp_zero, one_mul, step_zero (by linarith [hy i hi]), mul_zero]
  | succ n ih =>
    have ht (u : ℝ) : step (exp (n+1) * u) =
        tooth (exp n * u) + step (exp n * u) := by
      rw [tooth, sub_add_cancel, add_comm, exp_add, mul_assoc]
    simp_rw [Nat.cast_succ, ht, mul_add, Finset.sum_add_distrib]
    refine (norm_add_le _ _).trans
      ((add_le_add (h.use hM he z t (Nat.cast_nonneg n)) ih).trans ?_)
    rw [← add_mul, ← add_mul, ← add_mul]
    have := one_le_logCost t
    have := h.nonneg
    gcongr
    linarith

variable {X Y : ℝ}

private lemma threshold (hX : 1 ≤ X) (hY : X ≤ Y) (hY' : Y ≤ 2*X)
    {n : ℕ} (hn : 20 + log X ≤ n) :
    ∃ z : ℝ, -1 ≤ z ∧ ∀ q : ℕ, 0 < (q : ℝ) →
      step (exp n * (log q - log X - z)) = if Y < q then 1 else 0 := by
  have hXp : 0 < X := by linarith
  have hYp : 0 ≤ Y := by linarith
  let Z : ℝ := ⌊Y⌋₊
  have Zq (q : ℕ) : q ≤ Z ↔ q ≤ Y := Nat.cast_le.trans (Nat.le_floor_iff hYp)
  have hZ : 1 ≤ Z := by simpa using (Zq 1).mpr (by simpa using hX.trans hY)
  have hZp : 0 < Z := by linarith
  refine ⟨log Z - log X, ?_, ?_⟩
  · have h : X ≤ exp 1 * Z := by
      have : X ≤ Z + 1 := hY.trans (Nat.lt_floor_add_one Y).le
      nlinarith [add_one_le_exp 1]
    have := log_le_log hXp h
    rw [log_mul (by positivity) hZp.ne', log_exp] at this
    linarith
  intro q hq
  rw [sub_sub_sub_cancel_right]
  split_ifs with h
  · have hZq : ⌊Y⌋₊ < q :=
      lt_of_not_ge fun h' => not_le.mpr h ((Nat.le_floor_iff hYp).mp h')
    have h1 : Z + 1 ≤ q := by unfold Z; exact_mod_cast hZq
    have hdy : 1 / (Z + 1) ≤ log q - log Z := by
      calc
        _ = 1 - ((Z + 1) / Z)⁻¹ := by field_simp; ring
        _ ≤ _ := by
          rw [← log_div hq.ne' hZp.ne']
          exact (one_sub_inv_le_log_of_pos (by positivity)).trans (by gcongr)
    apply step_one
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdy (exp_pos n).le)
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (exp_le_exp.mpr hn)
    rw [exp_add, exp_log hXp]
    have : Z ≤ Y := Nat.floor_le hYp
    nlinarith [add_one_le_exp 20]
  · apply step_zero
    have hdy := sub_nonpos.mpr (log_le_log hq ((Zq q).mpr (not_lt.mp h)))
    exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hdy).trans (by norm_num)

lemma interval_bound (h : Toll tooth C) (hy : ∀ i ∈ s, y i ≤ 2) (hM : 0 ≤ M)
    (he : ∀ t, ‖∑ i ∈ s, w i * osc (t * y i)‖ ≤ M * logCost t)
    (hX : 1 ≤ X) (hY : X ≤ Y) (hY' : Y ≤ 2*X)
    {q : ι → ℕ} (hq : ∀ i, 0 < (q i : ℝ))
    (hlog : ∀ i, y i = log (q i) - log X)
    (t : ℝ) :
    ‖∑ i ∈ s.filter (fun i => X < q i ∧ (q i : ℝ) ≤ Y), w i * osc (t * y i)‖ ≤
      (2 * (21 * (1 + log X))^2) * C * M * logCost t := by
  let n := ⌈20 + log X⌉₊
  have hn : 20 + log X ≤ n := Nat.le_ceil _
  have hn' : (n : ℝ) ≤ 21 * (1 + log X) := by
    have := log_nonneg hX
    exact (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  obtain ⟨z, hz, hz'⟩ := threshold hX le_rfl (by linarith) hn
  obtain ⟨Z, hZ, hZ'⟩ := threshold hX hY hY' hn
  let f (a : ℝ) (i : ι) := w i * osc (t * y i) * step (exp n * (y i - a))
  rw [Finset.sum_filter]
  have E (i : ι) : (if X < q i ∧ (q i : ℝ) ≤ Y then w i * osc (t * y i) else 0) =
      f z i - f Z i := by
    unfold f
    rw [hlog, hz' _ (hq i), hZ' _ (hq i)]
    by_cases hqX : X < q i
    · rcases lt_or_ge Y (q i) with lt | ge
      · simp [hqX, lt, lt.not_ge]
      · simp [hqX, ge, ge.not_gt]
    · simp [hqX, not_lt.mpr ((not_lt.mp hqX).trans hY)]
  simp_rw [E, Finset.sum_sub_distrib]
  refine (norm_sub_le _ _).trans ((add_le_add
    (step_bound h hy hM he hz t n) (step_bound h hy hM he hZ t n)).trans ?_)
  rw [← add_mul, ← add_mul, ← add_mul, ← two_mul]
  have := one_le_logCost t
  have := h.nonneg
  gcongr

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Cut
