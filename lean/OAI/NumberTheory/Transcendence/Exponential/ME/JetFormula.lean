module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Jets
public import OAI.NumberTheory.Transcendence.Exponential.ME.LocalArc
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-! # Jet formula at a point

Compute Taylor coefficients along normalized arcs. These are exactly the
arithmetic jets defined from scaled values.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Filter PowerSeries
open scoped Topology

namespace Point.LocalArc

variable {p : ℂ → Point} {P : Point}

private lemma line (a b : ℂ) :
    taylorSeries 0 (fun t => a + b*t) = PowerSeries.C a + PowerSeries.C b * X := by
  rw [taylorSeries_fun_add analyticAt_const (show AnalyticAt ℂ (fun t => b*t) 0 by fun_prop),
    taylorSeries_const_mul, taylorSeries_const, taylorSeries_fun_id, map_zero, add_zero]

private lemma euler (n : ℕ) (f : PowerSeries ℂ) :
    coeff n (X * PowerSeries.derivative f) = coeff n f * n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]

private def coef (f : ℂ → ℂ) (n : ℕ) := coeff n (taylorSeries 0 f)

private lemma ode {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {a b k d : ℂ} (h : ∀ᶠ t in 𝓝 (0 : ℂ),
      (b + k*t) * deriv f t - a * deriv g t = d * f t) (n : ℕ) :
    b * (coef f (n+1) * (n+1)) + k * (coef f n * n) - a * (coef g (n+1) * (n+1)) = d * coef f n := by
  have h₁ : AnalyticAt ℂ (fun t => b+k*t) 0 := by fun_prop
  have he := taylorSeries_congr h
  rw [taylorSeries_fun_sub (h₁.fun_mul hf.deriv) (analyticAt_const.fun_mul hg.deriv),
    taylorSeries_fun_mul h₁ hf.deriv, line, add_mul, mul_assoc,
    taylorSeries_const_mul, taylorSeries_const_mul, taylorSeries_deriv, taylorSeries_deriv] at he
  simpa only [map_sub, map_add, coeff_C_mul, coeff_derivative, euler, coef]
    using congrArg (coeff n) he

private lemma pair_eq (hp : LocalArc p P) (v : Frame) (n : ℕ) :
    (coef (fun t => ((p t).state v).x) n, coef (fun t => ((p t).state v).y) n)
      = (P.state v).pair n := by
  induction n with
  | zero => simp [coef, hp.zero, FrameState.pair]
  | succ n ih =>
    have eq := hp.equation v
    dsimp only at eq
    have hx := ode (hp.analytic_x v) (hp.analytic_y v) (eq.mono fun _ e => e.1) n
    have hy := ode (hp.analytic_y v) (hp.analytic_x v) (eq.mono fun _ e => e.2) n
    rw [FrameState.pair, ← ih]
    simp only [FrameState.step, show (P.state v).a = P.A from rfl,
      show (P.state v).b = P.B from rfl]
    have hk := K_ne (hp.zero ▸ hp.ne)
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply Prod.ext <;> dsimp only <;> rw [eq_div_iff (mul_ne_zero (by norm_num) hn)] <;>
      apply mul_left_cancel₀ hk <;> unfold K at *
    · linear_combination 6*P.B * hx + 6*P.A * hy
    · linear_combination 6*P.A^2 * hx + 6*P.B * hy

variable {k d L : ℕ}

private lemma factor (hs : P.s ≠ 0) (v : Frame) (c : Col k d) :
    P.s^(12*k) * column c v P.z =
      c.val P.A P.B (P.state v).x (P.state v).y := by
  rw [column_apply]
  dsimp only [Col.val, A, B, state]
  simp only [mul_pow, inv_pow]
  have he : P.s^(12*k) * P.s^c.x = (P.s^4)^c.b * (P.s^6)^c.a * P.s^c.e := by
    rw [← pow_add, ← c.weight, pow_add, pow_add, pow_mul, pow_mul]
  rw [← eq_div_iff (pow_ne_zero _ hs)] at he
  rw [he]
  ring

lemma col_eq (hp : LocalArc p P) (v : Frame) (c : Col k d) :
    taylorSeries 0 (fun t => (p t).s^(12*k) * column c v (p t).z) = (P.state v).colSeries c := by
  have hx : taylorSeries 0 (fun t => ((p t).state v).x) = (P.state v).xSeries := by
    ext n; rw [FrameState.xSeries, PowerSeries.coeff_mk]
    exact congrArg Prod.fst (hp.pair_eq v n)
  have hy : taylorSeries 0 (fun t => ((p t).state v).y) = (P.state v).ySeries := by
    ext n; rw [FrameState.ySeries, PowerSeries.coeff_mk]
    exact congrArg Prod.snd (hp.pair_eq v n)
  rw [taylorSeries_congr (hp.eventually.mono (fun t ht => factor ht.ne v c))]
  have ha := hp.analytic_A.fun_pow c.b
  have hb := hp.analytic_B.fun_pow c.a
  have h1 := (hp.analytic_x v).fun_pow c.x
  have h2 := (hp.analytic_y v).fun_pow c.e
  unfold Col.val
  rw [taylorSeries_fun_mul ((ha.fun_mul hb).fun_mul h1) h2,
    taylorSeries_fun_mul (ha.fun_mul hb) h1, taylorSeries_fun_mul ha hb,
    taylorSeries_fun_pow hp.analytic_A, taylorSeries_fun_pow hp.analytic_B,
    taylorSeries_fun_pow (hp.analytic_x v), taylorSeries_fun_pow (hp.analytic_y v),
    taylorSeries_congr hp.a, taylorSeries_congr hp.b,
    taylorSeries_const, line, hx, hy]
  rfl

/-- Jet formula. -/
theorem test_eq (hp : LocalArc p P) (v : Frame) (Q : ArrayCoeff k d L) (r : ℕ) :
    taylorSeries 0 (fun t => (p t).s^(12*k) * testFn Q r v (p t).z) =
      (P.state v).testSeries Q r := by
  have he (t : ℂ) : (p t).s^(12*k) * testFn Q r v (p t).z =
      ∑ c, (Q.test r c : ℂ) * ((p t).s^(12*k) * column c v (p t).z) := by
    rw [testFn, columns_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _
  have ha (c : Col k d) : AnalyticAt ℂ
      (fun t => (Q.test r c : ℂ) * ((p t).s^(12*k) * column c v (p t).z)) 0 :=
    analyticAt_const.mul ((hp.s.pow _).mul (hp.holo (log_column c v).holo))
  rw [funext he, taylorSeries_fun_sum (fun c _ => ha c), FrameState.testSeries]
  exact Finset.sum_congr rfl fun c _ => by rw [taylorSeries_const_mul, hp.col_eq]

end Point.LocalArc

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
