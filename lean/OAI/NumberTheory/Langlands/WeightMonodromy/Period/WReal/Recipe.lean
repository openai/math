module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal.Stock
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WGauss
import OAI.ArithmeticGeometry.Langlands.FF.GaloisLog
import OAI.ArithmeticGeometry.Langlands.Adic.Degree
import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective
import OAI.NumberTheory.Langlands.DegreeMap
import OAI.ArithmeticGeometry.Langlands.ExpEstimates
import OAI.RingTheory.Langlands.LogBasic

/-!
# Evaluation recipe: log ratio shift, estimates for t and the coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal

open ArithmeticGeometry.Langlands Langlands RingTheory.Langlands

open FF B Adic

variable [Theory] {p : ℕ} [Fact p.Prime]

abbrev tau (p : ℕ) [Fact p.Prime] : RingB p := t p (Cp p) _

def coeff (p : ℕ) [Fact p.Prime] (e k : ℕ) : RingB p :=
  (k.factorial : ℚ_[p])⁻¹ • ((e : RingB p) * tau p) ^ k

lemma coeff_zero (e : ℕ) : coeff p e 0 = 1 := by simp [coeff]
lemma coeff_one (e : ℕ) : coeff p e 1 = e * tau p := by simp [coeff]

variable {x y : RingB p}

lemma Thin.mul (hx : Thin x) (hy : Thin y) : Thin (x * y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a + b, fun n => ?_⟩
  rw [Nat.cast_add, add_mul, pRad_add, gauss_mul]
  exact mul_le_mul (ha _) (hb _) (pRad_nonneg ..) (gauss_nonneg ..)

lemma Thin.pow (hx : Thin x) (n : ℕ) : Thin (x ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨0, by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hx

private lemma thin_of {x : RingB p} {r : ℝ} (hr : 0 < r)
    (hx : ∀ n : ℕ, r * pRad p n ≤ gauss ((p:ℝ) ^ n) x) : Thin x := by
  obtain ⟨d, rfl⟩ := exists_pRad_eq p hr
  obtain ⟨k, hk⟩ := exists_nat_ge d
  refine ⟨k + 1, fun n => le_trans ?_ (hx n)⟩
  rw [← pRad_add, pRad_le_pRad]
  push_cast
  nlinarith

lemma thin_nat {n : ℕ} (hn : 0 < n) : Thin (n : RingB p) := by
  refine thin_of (by rw [norm_pos_iff]; exact_mod_cast hn.ne' : 0 < ‖(n : ℚ_[p])‖) fun m => ?_
  rw [← map_natCast (algebraMap ℚ_[p] (RingB p)), gauss_algebraMap]
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa using pRad_le_pRad (p := p) |>.mpr (Nat.cast_nonneg m)

lemma thin_tau [Theta] [TLaws] : Thin (tau p) := by
  have h : (1:ℝ) ∈ Region.allPlus := (zero_lt_one : (0:ℝ)<1)
  refine thin_of (gauss_pos 1 (show tau p ≠ 0 from t_ne_zero)) (fun n => ?_)
  have e := gauss_phi (h := fits_allPlus_zpow p n .allPlus) h (t p (Cp p) _)
  rw [phi_t, zpow_natCast, zpow_natCast, gauss_smul, norm_pow, Padic.norm_p, one_mul] at e
  rw [pRad_nat, mul_comm]
  exact e.le

lemma high_nat (n : ℕ) : High 1 (n : RingB p) 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact high_zero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add level_one.high

private lemma term (hx : High 1 x 1) (n : ℕ) (c : ℚ_[p])
    (hc : ‖c‖ ≤ (pExpRadius p)⁻¹ ^ n) : High 1 (c • x ^ (n + 1)) 1 := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hr : (pExpRadius p)⁻¹ ≤ (p:ℝ) := by
    rw [pExpRadius, ← Real.rpow_neg (by linarith)]
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (show -(-1 / ((p:ℝ) - 1)) ≤ 1 by
      rw [← neg_div, div_le_iff₀ (by linarith)]
      linarith)).trans_eq (Real.rpow_one _)
  rw [High, gauss_smul, gauss_pow]
  refine le_trans (mul_le_mul (hc.trans (pow_le_pow_left₀
    (inv_nonneg.mpr (pExpRadius_pos p).le) hr n))
    (pow_le_pow_left₀ (gauss_nonneg ..) hx.le (n + 1))
    (pow_nonneg (gauss_nonneg ..) _) (by positivity)) ?_
  rw [pRad_one, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow, one_mul]

section
variable [WittData]

private lemma high_mu :
    High 1 (teich p .allPlus (eps p (Cp p)) - 1) 1 := by
  have he := Tilt.norm_sharp_add_sub_le (eps p (Cp p) - 1) 1
  rw [sub_add_cancel, sharp_eps, map_one, norm_one, max_eq_right eps_near.le, mul_one,
    add_comm, ← sub_sub, sub_self, zero_sub, norm_neg, Tilt.norm_sharp, eps_cp] at he
  let x := WGauss.teich p (Tilt.eps p) - 1
  have hx : Ainf.High 1 x (1 * 1) := by
    apply WGauss.high_red zero_lt_one _ (by norm_num)
    rw [show x = _ from rfl, map_sub, WGauss.red_teich, map_one, Deep, pRad_one]
    exact he
  rw [one_mul, Ainf.High, ← gauss_tunnel zero_lt_one] at hx
  unfold x WGauss.teich at hx
  rw [map_sub, map_one, tunnel, ofWitt_teichmuller, ← eps_cp] at hx
  exact hx

lemma high_tau : High 1 (tau p) 1 := by
  unfold High tau t pLog
  refine gauss_tsum_le (pRad_nonneg ..) fun n => ?_
  rw [pLogTerm_eq ℚ_[p], gauss_neg]
  exact term high_mu.symm _ _ (pExpRadius_succ ..)

lemma high_coeff (e : ℕ) {k : ℕ} (hk : k ≠ 0) : High 1 (coeff p e k) 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact term (by simpa using (high_nat (p := p) e).mul high_tau) n _ (pExpRadius_factorial ..)

end

variable {P : Spread}

omit [Theory] in
private lemma periodic {x : C P} (hx : ‖x‖ = 1)
    (hf : ∀ i, P.base.galMap i • x.sharp = x.sharp) :
    ∃ n : ℕ, 0 < n ∧ ‖x ^ n - 1‖ < 1 := by
  obtain ⟨i, hi⟩ := AbsGal.degree_surjective P.L (Multiplicative.ofAdd 1)
  let k := resDegree ℚ_[P.p] P.L
  have hk : 0 < k := P.base.base.local_resDegree_pos P.isometry_base.continuous
  have hg : AbsGal.degree ℚ_[P.p] (P.base.galMap i) =
      Multiplicative.ofAdd (k : ZHat) := by
    rw [AbsGal.degree_galMap _ P.isometry_base.continuous, hi]
    exact congrArg Multiplicative.ofAdd (nsmul_one k : k • (1 : ZHat) = k)
  obtain ⟨n, hn, hpn⟩ : ∃ n : ℕ, 0 < n ∧ P.p ^ k=n + 1 := by
    have := one_lt_pow₀ (Fact.out : P.p.Prime).one_lt hk.ne'
    exact ⟨P.p ^ k - 1, by omega, by omega⟩
  rw [← Tilt.norm_sharp] at hx
  have h := cp_residue hg hx.le
  rw [hf, norm_sub_rev, hpn, pow_succ, ← sub_one_mul, norm_mul, hx, mul_one] at h
  exact ⟨n, hn, near_one_of_sharp (by rwa [map_pow])⟩

theorem eval_point {z : C P} {e : ℕ} (he : 0 < e)
    (hz : Depth P.p z (1 / e)) (hf : ∀ i, P.base.galMap i • z.sharp = z.sharp) :
    ∃ a : RingB P.p, frob P.p _ a = P.p * a ∧
      ∀ i,
        P.base.galMap i • a +
          ((e : ℚ_[P.p]) * Tilt.kummer z (P.base.galMap i)) • tau P.p =
        a + (Tilt.kummerP P.p (P.base.galMap i) : ℚ_[P.p]) • tau P.p := by
  let x := (Tilt.pFlat P.p).val / z ^ e
  have hx : ‖x‖ = 1 := by
    unfold x
    have h := hz.pow e
    rw [mul_one_div_cancel (by positivity)] at h
    rw [norm_div, h.norm_eq, show ‖(Tilt.pFlat P.p).val‖ = _ from Tilt.norm_pFlat _, ← pRad_one]
    exact div_self (pRad_pos ..).ne'
  obtain ⟨n, hn, h⟩ := periodic hx (fun i => by
    rw [show x.sharp = _ from map_div₀ Tilt.sharp _ _, map_pow, Tilt.sharp_pFlat, smul_div₀',
      smul_pow', hf]
    rw [← map_natCast (algebraMap ℚ_[P.p] (Cp P.p)), Cp.smul_algebraMap_base])
  refine ⟨(n : ℚ_[P.p])⁻¹ • logTeich P.p _ (x ^ n), ?_, fun i => ?_⟩
  · rw [map_smul, frob_apply, phi_logTeich h, zpow_one, smul_comm, Algebra.smul_def
        (P.p : ℚ_[P.p]), map_natCast]
  · let g := P.base.galMap i
    let u := Tilt.kummerP P.p g - Tilt.kummer z g * e
    have hg : g • (x ^ n) = Tilt.epsPow P.p (u * n) * x ^ n := by
      rw [smul_pow', Tilt.epsPow_mul_natCast, ← mul_pow]
      unfold x u
      rw [smul_div₀', smul_pow', Tilt.smul_pFlat, Tilt.smul_eq_kummer hz.ne_zero (hf i),
        mul_pow, mul_div_mul_comm, Tilt.epsPow_sub, Tilt.epsPow_mul_natCast]
    rw [smul_comm _ (n : ℚ_[P.p])⁻¹, smul_logTeich _ h, hg,
      logTeich_mul (near_one_of_sharp (by simp)) h, logTeich_epsPow,
      smul_add, smul_smul, PadicInt.coe_mul, PadicInt.coe_natCast, mul_comm (u : ℚ_[P.p]),
      inv_mul_cancel_left₀ (by exact_mod_cast hn.ne')]
    unfold u tau
    rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_natCast, mul_comm _ (e : ℚ_[P.p]), sub_smul]
    abel

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal
