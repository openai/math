module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Claim
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.Prices
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Uniform gain from propagation
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Towline

open Real Filter WeightMonodromy.LT.CP
open Propagation Asymptotics

variable {S : Finset Nat.Primes} {B : ℝ}

private def rate (T : ℝ) := ((log T)^3)⁻¹

public lemma sizes : ∀ᶠ T in atTop, ∀ W ≥ T, √T ≤ room T W ∧ room T W ≤ W := by
  have low : ∀ᶠ T in atTop, √T ≤ room T T := late fun t => by
    growth unfold [room] [huge t]
  filter_upwards [low, eventually_gt_atTop 0,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T h tp r W hW
  exact ⟨h.trans (div_le_div_of_nonneg_right hW (by positivity)),
    div_le_self (tp.le.trans hW) (one_le_pow₀ r)⟩

public structure Setup (S : Finset Nat.Primes) (B T W : ℝ) (d : Trial) : Prop where
  valid : d.Valid S B
  t : d.t = T+1
  n : d.n = W
  m : d.m = room T W
  width : d.δ = 1/T
  root : |d.logRoot| ≤ B*W

private lemma ratio {T W} {d : Trial} (h : Setup S B T W d) (p : 0 < W) :
    d.lam = rate T := by
  rw [Trial.lam, h.m, h.n, rate, room, div_right_comm, div_self p.ne', one_div]

private lemma mass_nn (X) : 0 ≤ mass X := by
  refine Finset.sum_nonneg fun p _ => div_nonneg (log_nonneg ?_) (by positivity)
  exact_mod_cast p.property.one_lt.le

private lemma moderate {D N : ℝ} {T : ℕ → ℝ} (top : Tendsto T atTop atTop)
    {t x : ℕ → ℝ} (time : ∀ i, t i = T i + 1) (h : ∀ i, |x i| ≤ D*(T i)^N) :
    Propagation.Moderate t x := by
  intro ε hp
  have v := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N ε hp).const_mul D
  rw [mul_zero] at v
  filter_upwards [top.eventually (v.eventually (ge_mem_nhds zero_lt_one))] with i hi
  change D * ((T i)^N * exp (-ε * T i)) ≤ 1 at hi
  rw [neg_mul, exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_one (exp_pos _)] at hi
  rw [time]
  exact (h i).trans (hi.trans (exp_le_exp.mpr (by linarith)))

private lemma regime {T W : ℕ → ℝ} {N : ℝ} (b : 1 ≤ B)
    (top : Tendsto T atTop atTop) (tp : ∀ i, 0 < T i)
    (wt : ∀ i, T i ≤ W i) (up : ∀ i, W i ≤ (T i)^N)
    {d : ℕ → Trial} (s : ∀ i, Setup S B (T i) (W i) (d i))
    (quiet : ∀ i, mass (d i).failures ≤ threshold (T i)) :
    Regime d S B := by
  have wp i := (tp i).trans_le (wt i)
  have large : ∀ᶠ i in atTop, √(T i) ≤ (d i).m := by
    filter_upwards [top.eventually sizes] with i hi
    rw [(s i).m]
    exact (hi _ (wt i)).1
  exact
    { bound := b
      valid := Eventually.of_forall fun i => (s i).valid
      t := tendsto_atTop_mono (fun i => (le_add_of_nonneg_right zero_le_one).trans (s i).t.ge) top
      n := tendsto_atTop_mono (fun i => (wt i).trans (s i).n.ge) top
      m := tendsto_atTop_mono' _ large (tendsto_sqrt_atTop.comp top)
      mod_n := moderate (D := 1) (N := N) top (fun i => (s i).t) (fun i => by
        rw [(s i).n, abs_of_pos (wp i), one_mul]
        exact up i)
      mod_root := moderate top (fun i => (s i).t) (fun i =>
        (s i).root.trans (mul_le_mul_of_nonneg_left (up i) (by positivity)))
      scale := by
        rw [isLittleO_iff]
        intro ε hp
        have h : ∀ᶠ x in atTop, (√√x)⁻¹ ≤ ε * rate x := late fun t => by
          growth unfold [rate] [hp, huge t]
        filter_upwards [top.eventually h,large] with i hi l
        have v := tp i
        rw [ratio (s i) (wp i), norm_eq_abs, abs_of_nonneg (by positivity), norm_eq_abs]
        exact (inv_anti₀ (by positivity) (sqrt_le_sqrt l)).trans
          (hi.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le))
      width := by
        rw [isLittleO_iff]
        intro ε hp
        have h : ∀ᶠ x in atTop, 1/x ≤ ε * rate x := late fun t => by
          growth unfold [rate] [hp, huge t]
        filter_upwards [top.eventually h] with i hi
        have v := tp i
        rw [(s i).width, ratio (s i) (wp i), norm_eq_abs, abs_of_nonneg (by positivity), norm_eq_abs]
        exact hi.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le)
      few := by
        rw [isLittleO_iff]
        intro ε hp
        have h : ∀ᶠ x in atTop, threshold x ≤ ε * (rate x)^2 := late fun t => by
          growth unfold [rate, threshold] [hp, huge t]
        filter_upwards [top.eventually h] with i hi
        rw [ratio (s i) (wp i), norm_eq_abs, abs_of_nonneg (mass_nn _),
          norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (quiet i).trans hi }

/-- Uniform exponential gain for trials at the sweeping scales. -/
public lemma drift (hp : Propagation.Claim) (S : Finset Nat.Primes) {B C : ℝ}
    (b : 1 ≤ B) (c : 1 ≤ C) (N : ℝ) :
    ∃ g > 0, ∀ᶠ T in atTop, ∀ W ≥ T, W ≤ T^N →
      ∀ d : Trial, Setup S B T W d → mass d.failures ≤ threshold T →
      mass (d.spikes C) ≤ exp (-g*T) := by
  simp only [eventually_atTop]
  by_contra! hx
  let w (i : ℕ) : ℝ := 1/(i+1 : ℝ)
  have z : Tendsto w atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose T ti W wt up d s quiet spike using fun i => hx (w i) (by unfold w; positivity) (i+1)
  have top : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun i => (le_add_of_nonneg_right zero_le_one).trans (ti i))
      tendsto_natCast_atTop_atTop
  have tp (i) : 0 < T i := lt_of_lt_of_le (by positivity) (ti i)
  obtain ⟨a, ha, low⟩ := hp d S B (regime b top tp wt up s quiet) C c
  obtain ⟨i, hi, hi'⟩ := (low.and (z.eventually (ge_mem_nhds ha))).exists
  refine not_le.mpr (spike i) ((le_abs_self _).trans (hi.trans (exp_le_exp.mpr ?_)))
  dsimp only
  rw [(s i).t]
  linarith [mul_le_mul_of_nonneg_right hi' (tp i).le]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Towline
