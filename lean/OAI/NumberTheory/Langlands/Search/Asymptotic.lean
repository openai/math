module

public import OAI.NumberTheory.Langlands.Search.Finite

/-! Asymptotic single scan estimates. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open Filter Topology

private lemma b_top : Tendsto (fun n => (B n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => (n_lt_B n).le) tendsto_id)

variable (g : ℕ)

private lemma b_sq_le_t (n : ℕ) : (B n : ℝ) ^ 2 ≤ T g n := by
  exact_mod_cast Nat.le_of_dvd (T_pos g n) (B_pow_dvd_T g n (show 2 ≤ 100 by decide))

private lemma t_top : Tendsto (fun n => (T g n : ℝ)) atTop atTop :=
  tendsto_atTop_mono (b_sq_le_t g) ((tendsto_pow_atTop (by decide)).comp b_top)

/-- Superpolynomial decay. -/
public lemma super_decay (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => (T g n : ℝ) ^ k * Real.exp (-((B n : ℝ) ^ 2) / c))
      atTop (𝓝 0) := by
  let a := ((100 * (g+1) : ℕ) : ℝ)
  have u (n) : (T g n : ℝ) = Real.exp (a * (B n : ℝ) * Real.log 2) := by
    rw [T_eq, N_eq, mul_assoc]
    unfold a
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    push_cast; rfl
  simp_rw [u, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.tendsto_exp_atBot.comp
  apply tendsto_atBot_mono' _ _ (tendsto_neg_atTop_atBot.comp b_top)
  filter_upwards [b_top.eventually (eventually_ge_atTop ((1 + k*a * Real.log 2) * c))]
    with n hn
  dsimp only [Function.comp_apply]
  linear_combination mul_le_mul_of_nonneg_left
    ((le_div_iff₀ hc).mpr hn) (B_pos' n).le

private abbrev C := (Real.sqrt (2 * Real.pi))⁻¹

public lemma pScan_bounds :
    ∀ᶠ n in atTop,
      0 < pScan g n 0 ∧
      tailBase g n * T g n / (B n : ℝ) ^ 10 ≤ pScan g n 0 ∧
      pScan g n 0 ≤ tailBase g n * T g n * (B n : ℝ) ^ 10 := by
  have p (r : ℕ) (hr : r ≠ 0) : Tendsto (fun n => (B n : ℝ)^r) atTop atTop :=
    (tendsto_pow_atTop hr).comp b_top
  have decay : Tendsto (fun n => (T g n : ℝ) ^ 3 / (B n : ℝ) ^ 4 *
      Real.exp (-((B n : ℝ) ^ 2) / 4)) atTop (𝓝 0) := by
    simp_rw [div_mul_eq_mul_div]
    exact (super_decay g 3 (show (0:ℝ)<4 by norm_num)).div_atTop (p 4 (by decide))
  have t : Tendsto (fun n => 1 / (T g n : ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide)).comp (t_top g))
  have u := ((tendsto_const_nhds (x := 1)).sub t).mul_const C |>.sub decay
  simp only [sub_zero, one_mul] at u
  have z : Tendsto (fun n => 1 / (B n : ℝ)^6) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (p 6 (by decide))
  filter_upwards [eventually_ge_atTop 2,
    (p 2 (by decide)).eventually (eventually_ge_atTop C),
    z.eventually_lt u (by unfold C; positivity)] with n hn hc q
  have := T_pos' g n
  have := B_pos' n
  have := tailBase_pos g n
  have h : tailBase g n * T g n / (B n : ℝ)^10 ≤ pScan g n 0 := by
    refine le_trans ?_ (pScan_lower g (hn.trans_lt (n_lt_B n)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left q.le (by positivity))
    exact le_of_eq (by ring)
  refine ⟨lt_of_lt_of_le (by positivity) h, h, (pScan_upper ..).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)

public lemma scanErr_ratio (z : ℝ) :
    Tendsto (fun n => scanErr g n z (B n) / pScan g n 0) atTop (𝓝 0) := by
  have t := (super_decay g 3 (show (0:ℝ)<4 by norm_num)).const_mul (2 * Real.exp (-z))
  rw [mul_zero] at t
  refine squeeze_zero' ?_ ?_ t
  · filter_upwards [pScan_bounds g] with n h
    have := h.1
    have := tailBase_pos g n
    change 0 ≤ scanErr .. / _
    unfold scanErr
    positivity
  filter_upwards [pScan_bounds g] with n h
  have := B_pos' n
  have := tailBase_pos g n
  have p (k) (hk : k ≤ 100) : (B n : ℝ) ^ k ≤ T g n := by
    exact_mod_cast Nat.le_of_dvd (T_pos g n) (B_pow_dvd_T g n hk)
  have w : (Fintype.card (Win g n) : ℝ) ≤ (T g n : ℝ) ^ 3 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (p 8 (by decide))
      (sq_nonneg (T g n : ℝ))).trans_eq (by ring))
    exact_mod_cast win_card_le g n
  have b : tailBase g n ≤ pScan g n 0 := by
    refine le_trans ?_ h.2.1
    rw [le_div_iff₀ (by positivity)]
    gcongr
    exact p _ (by decide)
  rw [div_le_iff₀ h.1, scanErr, sub_eq_add_neg, Real.exp_add, ← neg_div]
  calc
    _ ≤ (T g n : ℝ) ^ 3 * (2 * (pScan g n 0 *
          (Real.exp (-z) * Real.exp (-((B n : ℝ)^2)/4)))) := by gcongr
    _ = _ := by ring

private def factor (z z' : ℝ) (n : ℕ) :=
  Real.exp ((z - z') - |(z - z') / T g n| * B n - ((z - z') / T g n) ^ 2)

private lemma factor_lim (z z' : ℝ) :
    Tendsto (factor g z z') atTop (𝓝 (Real.exp (z - z'))) := by
  have p : Tendsto (fun n => (B n : ℝ) / T g n) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) ?_ b_top.inv_tendsto_atTop
    intro n
    change _ ≤ (B n : ℝ)⁻¹
    rw [← one_div, div_le_div_iff₀ (T_pos' ..) (B_pos' _), ← sq, one_mul]
    exact b_sq_le_t g n
  have q : Tendsto (fun n => |(z-z') / T g n| * B n) atTop (𝓝 0) := by
    have q := p.const_mul |z-z'|
    rw [mul_zero] at q
    refine q.congr (fun n => ?_)
    rw [abs_div, abs_of_pos (T_pos' ..)]
    ring
  have t : Tendsto (fun n => (z-z') / T g n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (t_top g)
  unfold factor
  simpa using (((tendsto_const_nhds (x := z-z')).sub q).sub (t.pow 2)).rexp

public lemma pScan_ratio (z : ℝ) :
    Tendsto (fun n => pScan g n z / pScan g n 0) atTop (𝓝 (Real.exp (-z))) := by
  have l := ((tendsto_const_nhds (x := 1)).sub (scanErr_ratio g 0)).mul (factor_lim g 0 z)
  rw [sub_zero, one_mul, zero_sub] at l
  have u := ((factor_lim g z 0).inv₀ (Real.exp_pos _).ne').add (scanErr_ratio g z)
  rw [add_zero, sub_zero, ← Real.exp_neg] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l u ?_ ?_
  · filter_upwards [pScan_bounds g, eventually_ge_atTop 2] with n h hn
    have := win_nonempty g (hn.trans_lt (n_lt_B n))
    rw [one_sub_div h.1.ne', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (compare_pScan 0 z _ (B_pos' _).le) h.1.le
  · filter_upwards [pScan_bounds g, eventually_ge_atTop 2] with n h hn
    have := win_nonempty g (hn.trans_lt (n_lt_B n))
    change _ ≤ (factor ..)⁻¹ + _
    rw [← sub_le_iff_le_add, ← sub_div, ← one_div,
      factor, div_le_div_iff₀ h.1 (Real.exp_pos _), one_mul]
    exact compare_pScan z 0 _ (B_pos' _).le

end OAI.NumberTheory.Langlands.Search
