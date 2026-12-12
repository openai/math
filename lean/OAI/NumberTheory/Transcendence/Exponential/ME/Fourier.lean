module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Columns
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
import Mathlib.LinearAlgebra.Lagrange

/-! # Fourier expansions: holomorphy, integrality, growth
This file works directly with the integral q-series, independently
of modular transformations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open PowerSeries Metric

variable {q : ℂ}

private lemma eis_majorant (p : ℕ) (c : ℤ) (hq : ‖q‖ < 1) :
    ∃ g, HasSum g ((1 + |(c : ℝ)|) * (p+1).factorial / (1 - ‖q‖) ^ (p+2)) ∧
      ∀ n, ‖(eisCoeff p c n : ℂ) * q ^ n‖ ≤ g n := by
  rw [div_eq_mul_one_div]
  exact ⟨_, (hasSum_choose_mul_geometric_of_norm_lt_one (r := ‖q‖) (p+1)
    (by simpa using hq)).mul_left _, by
      intro n
      rw [← mul_assoc, norm_mul, norm_pow, mul_assoc (1 + _), ← Nat.cast_mul,
        ← Nat.ascFactorial_eq_factorial_mul_choose]
      gcongr
      unfold eisCoeff
      split
      · simp only [Int.cast_one, norm_one]
        refine one_le_mul_of_one_le_of_one_le (by simp) ?_
        exact_mod_cast (Nat.one_le_pow _ _ (Nat.succ_pos n)).trans
          (Nat.pow_succ_le_ascFactorial _ (p+1))
      · rw [Int.cast_mul, Int.cast_natCast, norm_mul, Complex.norm_intCast, Complex.norm_natCast]
        gcongr
        · simp
        · exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ p n).trans
            ((Nat.pow_le_pow_left (Nat.le_succ n) _).trans (Nat.pow_succ_le_ascFactorial ..))⟩

lemma hasSum_eis (p c) (hq : ‖q‖ < 1) :
    HasSum (fun n => (eisCoeff p c n : ℂ) * q ^ n) (eis p c q) := by
  obtain ⟨_, hs, hb⟩ := eis_majorant p c hq
  exact (hs.summable.of_norm_bounded hb).hasSum

lemma norm_eis_le (p c) (hq : ‖q‖ < 1) :
    ‖eis p c q‖ ≤ (1 + |(c : ℝ)|) * (p+1).factorial / (1 - ‖q‖) ^ (p+2) := by
  obtain ⟨_, hs, hb⟩ := eis_majorant p c hq
  exact tsum_of_norm_bounded hs hb

lemma analyticAt_eis (p c) (hq : ‖q‖ < 1) : AnalyticAt ℂ (eis p c) q := by
  apply analyticOnNhd_ball_of_hasSum (x := 0) (r := 1)
    (a := fun n => eisCoeff p c n) _ q (by simpa)
  simpa using (@hasSum_eis · p c)

lemma coeff_taylorSeries_eis (p c n) :
    coeff n (taylorSeries 0 (eis p c)) = eisCoeff p c n := by
  refine coeff_taylorSeries_of_eventually_hasSum (a := fun n => eisCoeff p c n) ?_ n
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with q hq
  rw [sub_zero]
  exact hasSum_eis p c (by simpa using hq)

@[simp] lemma eis_zero (p c) : eis p c 0 = 1 := by
  simpa [eisCoeff] using coeff_taylorSeries_eis p c 0

def eisSeries (p : ℕ) (c : ℤ) : PowerSeries ℤ := PowerSeries.mk (eisCoeff p c)

lemma taylorSeries_eis (p c) :
    taylorSeries 0 (eis p c) = (eisSeries p c).map (Int.castRingHom ℂ) := by
  ext
  rw [coeff_taylorSeries_eis, coeff_map, eisSeries, coeff_mk]
  rfl

variable {k d L : ℕ}

namespace Col

variable (c : Col k d)

lemma analyticAt_cusp (X Y : ℂ) (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (fun q => c.cusp q X Y) q := by
  unfold cusp val
  exact ((((analyticAt_eis _ _ hq).pow _).mul ((analyticAt_eis _ _ hq).pow _)).mul
    analyticAt_const).mul ((((analyticAt_eis _ _ hq).mul analyticAt_const).add
    analyticAt_const).pow _)

lemma cusp_smul (q X Y t : ℂ) :
    c.cusp q (t * X) (t * Y) = t ^ fiberDegree c.1 * c.cusp q X Y := by
  unfold cusp val
  rw [← fiber_degree, pow_add, mul_pow, show eq2 q * (t * X) + 12 * (t * Y) =
    t * (eq2 q * X + 12 * Y) from by ring, mul_pow]
  ring

/-- Integral series giving the expansion in q. -/
def cuspSeries (X Y : ℤ) : PowerSeries ℤ :=
  c.val (eisSeries 3 240) (eisSeries 5 (-504)) (C X)
    (eisSeries 1 (-24) * C X + C (12 * Y))

lemma taylorSeries_cusp_int (X Y : ℤ) :
    taylorSeries 0 (fun q => c.cusp q X Y) =
      (c.cuspSeries X Y).map (Int.castRingHom ℂ) := by
  have h (p c) := analyticAt_eis p c (q := 0) (by simp)
  unfold cusp cuspSeries val eq2 eq4 eq6
  simp (disch := fun_prop) only [taylorSeries_fun_mul, taylorSeries_fun_pow,
    taylorSeries_fun_add, taylorSeries_const, taylorSeries_eis]
  simp [map_ofNat]

lemma coeff_taylorSeries_cusp_int (X Y : ℤ) (n) :
    coeff n (taylorSeries 0 (fun q => c.cusp q X Y)) =
      (coeff n (c.cuspSeries X Y) : ℤ) := by
  rw [taylorSeries_cusp_int, coeff_map]
  rfl

end Col

/-- Lagrange interpolation in X from integer nodes with Y fixed. -/
lemma exists_weights (k d) (X Y : ℂ) :
    ∃ w : Fin (total d + 1) → ℂ, ∀ (c : Col k d) (q : ℂ),
      c.cusp q X Y = ∑ i, w i * c.cusp q (i.val : ℂ) Y := by
  let v : Fin (total d + 1) → ℂ := fun i => i.val
  have hv : Function.Injective v := fun _ _ h => Fin.ext (Nat.cast_inj (R := ℂ) |>.mp h)
  refine ⟨fun i => (Lagrange.basis Finset.univ v i).eval X, fun c q => ?_⟩
  let f : Polynomial ℂ :=
    c.val (Polynomial.C (eq4 q)) (Polynomial.C (eq6 q)) Polynomial.X
      (Polynomial.C (eq2 q) * Polynomial.X + Polynomial.C (12 * Y))
  have hd : f.natDegree ≤ total d := by
    unfold f Col.val
    compute_degree!
    rw [c.fiber_degree]
    have := fiber_degree_add c.1
    omega
  have hd' : f.degree < (Finset.univ : Finset (Fin (total d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact f.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd)
  have heval (z) : f.eval z = c.cusp q z Y := by simp [f, Col.cusp, Col.val]
  have he := congrArg (Polynomial.eval X) (Lagrange.eq_interpolate hv.injOn hd')
  simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, heval, v, mul_comm] using he

lemma exists_coeff_weights (k d) (X : ℂ) {θ : ℂ} (hθ : θ ≠ 0) :
    ∃ w : Fin (total d + 1) → ℂ, ∀ (c : Col k d) (m : ℕ),
      θ ^ frequency c.1 * coeff m (taylorSeries 0 (fun q => c.cusp q X θ)) =
        ∑ i, w i * (coeff m (c.cuspSeries i.val 1) : ℤ) := by
  obtain ⟨w, hw⟩ := exists_weights k d (X / θ) 1
  let v i := θ ^ total d * w i
  refine ⟨v, fun c m => ?_⟩
  have he : (fun q => θ ^ frequency c.1 * c.cusp q X θ) =
      (fun q => ∑ i, v i * c.cusp q (i.val : ℂ) 1) := by
    funext q
    have := c.cusp_smul q (X / θ) 1 θ
    rw [mul_one, mul_div_cancel₀ _ hθ] at this
    rw [this, hw, ← mul_assoc, ← pow_add, add_comm, fiber_degree_add]
    simp_rw [v, mul_assoc]
    rw [Finset.mul_sum]
  rw [← coeff_C_mul, ← taylorSeries_const_mul, he, taylorSeries_fun_sum, map_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [taylorSeries_const_mul, coeff_C_mul, ← c.coeff_taylorSeries_cusp_int,
      Int.cast_one, Int.cast_natCast]
  · exact fun _ _ => analyticAt_const.mul (c.analyticAt_cusp _ _ (by simp))

namespace Col

variable (c : Col k d)

lemma norm_val_le {E4 E6 X B : ℂ} {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (h4 : ‖E4‖ ≤ U) (h6 : ‖E6‖ ≤ U) (hX : ‖X‖ ≤ V) (hB : ‖B‖ ≤ U * V) :
    ‖c.val E4 E6 X B‖ ≤ U ^ (12*k + total d) * V ^ total d := by
  simp only [val, norm_mul, norm_pow]
  have td : c.x + c.e ≤ total d := by
    rw [c.fiber_degree]; have := fiber_degree_add c.1; omega
  calc
    _ ≤ U ^ c.b * U ^ c.a * V ^ c.x * (U * V) ^ c.e := by gcongr
    _ = U ^ (c.b + c.a + c.e) * V ^ (c.x + c.e) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr U ^ ?_ * V ^ ?_; have := c.weight; omega

lemma norm_cusp_le {ρ V : ℝ} {X Y : ℂ} (hq : ‖q‖ ≤ ρ) (hr : ρ < 1)
    (hV : 1 ≤ V) (hX : ‖X‖ ≤ V) (hY : ‖Y‖ ≤ V) :
    ‖c.cusp q X Y‖ ≤ (10^6 / (1 - ρ)^7) ^ (12*k + total d) * V ^ total d := by
  have hr0 := (norm_nonneg q).trans hq
  have hd : (1 - ρ)^7 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hp := sub_pos.mpr hr
  have hn (p : ℕ) (a : ℤ) (hp' : p+2 ≤ 7)
      (ha : (1 + |(a : ℝ)|) * ((p+1).factorial : ℝ) + 12 ≤ 10^6) :
      ‖eis p a q‖ + 12 ≤ 10^6 / (1 - ρ)^7 := by
    have hh : (1 - ρ)^7 ≤ (1 - ‖q‖)^(p+2) :=
      (pow_le_pow_of_le_one hp.le (by linarith) hp').trans (by gcongr)
    apply (le_div_iff₀ (by positivity)).mpr
    rw [add_mul]
    refine le_trans (add_le_add ?_ (mul_le_of_le_one_right (by norm_num) hd)) ha
    exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans
      ((le_div_iff₀ ((pow_pos hp _).trans_le hh)).mp (norm_eis_le p a (hq.trans_lt hr)))
  have h2 := hn 1 (-24) (by decide) (by norm_num [Nat.factorial])
  apply c.norm_val_le _ hV _ _ hX
  · apply (norm_add_le ..).trans
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))
    unfold eq2
    rw [add_mul]
    gcongr
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · exact le_trans (le_add_of_nonneg_right (by norm_num)) (hn _ _ (by decide) (by norm_num [Nat.factorial]))
  · exact le_trans (le_add_of_nonneg_right (by norm_num)) (hn _ _ (by decide) (by norm_num [Nat.factorial]))

lemma abs_coeff_cuspSeries_le (i : Fin (total d + 1)) (n : ℕ) :
    |((coeff n (c.cuspSeries i.val 1) : ℤ) : ℝ)| ≤
      (10^6 / (1 - 1/2)^7) ^ (12*k + total d) * ((total d : ℝ)+1) ^ total d * 2^n := by
  rw [← Complex.norm_intCast, ← coeff_taylorSeries_cusp_int, Int.cast_natCast, Int.cast_one,
    ← div_inv_eq_mul, ← inv_pow, ← one_div]
  apply norm_coeff_taylorSeries_le (by norm_num)
  · apply DifferentiableOn.diffContOnCl_ball _ (closedBall_subset_ball (show 1/2 < (1:ℝ) by norm_num))
    exact fun q hq => (c.analyticAt_cusp _ _ (by simpa using hq)).differentiableAt.differentiableWithinAt
  · intro q hq
    have : ‖q‖ = 1/2 := by simpa using hq
    refine c.norm_cusp_le this.le (by norm_num) (by simp) ?_ (by simp)
    rw [Complex.norm_natCast]
    exact_mod_cast i.isLt.le

end Col

namespace ArrayCoeff

variable (P : ME.ArrayCoeff k d L)

lemma analyticAt_testCusp (r) (X Y : ℂ) (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (fun q => P.testCusp r q X Y) q := by
  unfold testCusp
  exact Finset.analyticAt_fun_sum _ fun _ _ =>
    analyticAt_const.mul (Col.analyticAt_cusp _ _ _ hq)

/-- q-coefficients are integers. -/
lemma exists_int_coeff_taylorSeries_testCusp (r) (X Y : ℤ) (n) :
    ∃ a : ℤ, coeff n (taylorSeries 0 (fun q => P.testCusp r q X Y)) = a := by
  use ∑ c, P.test r c * coeff n (c.cuspSeries X Y)
  unfold testCusp
  rw [taylorSeries_fun_sum, map_sum, Int.cast_sum]
  · simp_rw [taylorSeries_const_mul, coeff_C_mul, Col.coeff_taylorSeries_cusp_int, Int.cast_mul]
  · exact fun c _ => analyticAt_const.mul (Col.analyticAt_cusp _ _ _ (by simp))

lemma norm_testCusp_le (r) {A ρ V : ℝ} {X Y : ℂ}
    (hA : ∀ c, |(P.test r c : ℝ)| ≤ A)
    (hq : ‖q‖ ≤ ρ) (hr : ρ < 1)
    (hV : 1 ≤ V) (hX : ‖X‖ ≤ V) (hY : ‖Y‖ ≤ V) :
    ‖P.testCusp r q X Y‖ ≤
      (d * (d * (k : ℝ))) *
        (A * ((10^6 / (1 - ρ)^7) ^ (12*k + total d) * V ^ total d)) := by
  rw [show d * (d * (k : ℝ)) = Fintype.card (Col k d) by simp [Col]]
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply norm_sum_le_of_le
  intro c _
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul (hA c) (c.norm_cusp_le hq hr hV hX hY) (norm_nonneg _)
    ((abs_nonneg _).trans (hA c))

end ArrayCoeff

end OAI.NumberTheory.Transcendence.Exponential.ME
