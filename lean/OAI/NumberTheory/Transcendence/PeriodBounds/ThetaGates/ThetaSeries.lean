module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Theta
public import OAI.NumberTheory.Transcendence.Modularity.CM.Characteristic
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Upper
import Mathlib.NumberTheory.ModularForms.Discriminant
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV

/-!
# Theta groundwork

Changing between the conventions in *Arithmetic estimates* §F9 and Mathlib's two-variable
Jacobi theta. Inversion and translation. Uses also the Unary/CM toolkit;
cf. that shifted computation of summability and inversion (here the
variable can be fully complex instead of torsion).
-/

@[expose] public section
noncomputable section

open Metric Filter Set ModularGroup
open scoped Matrix MatrixGroups Topology UpperHalfPlane Real

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

/-! ## Phases -/

section
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
lemma e_add (z w) : e (z+w) = e z * e w := ex_add ..
lemma e_sub (z w) : e (z-w) = e z / e w := ex_sub ..
lemma e_zero : e 0 = 1 := ex_zero
lemma e_one : e 1 = 1 := ex_one
lemma e_ne (z) : e z ≠ 0 := ex_ne _
lemma e_neg (z) : e (-z) = (e z)⁻¹ := ex_neg _
lemma e_int (n : ℤ) : e n = 1 := ex_ic _
lemma e_half : e (1/2) = -1 := ex_half
lemma e_nat_mul (n : ℕ) (z) : e (n*z) = e z ^ n := ex_nat ..
lemma e_int_mul (n : ℤ) (z) : e (n*z) = e z ^ n := ex_int ..
lemma e_q (h : ℝ) (z : ℂ) : e (z/h) = Function.Periodic.qParam h z := ex_q ..
lemma e_lt (τ : ℍ) : ‖e τ‖ < 1 := ex_lt _
lemma e_analytic (z : ℂ) : AnalyticAt ℂ e z := ex_ana _
end

lemma e_eq_int {z w : ℂ} (n : ℤ) (h : z = w+n) : e z = e w :=
  PadicLogarithms.Gross.Quadratic.Theta.e_eq_of_int n h

lemma e_quarter : e (1/4) = Complex.I := by
  refine (congrArg Complex.exp ?_).trans Complex.exp_pi_div_two_mul_I
  ring

lemma e_neg_quarter : e (-(1/4)) = -Complex.I := by
  rw [e_neg,e_quarter,Complex.inv_I]

lemma e_flip (z) : -e z = e (z+1/2) := by rw [e_add,e_half,mul_neg_one]

/-! ## Inversion helpers -/

open Modularity.CM.Θ (rt rt_sq)

lemma rt_ne (τ : ℍ) : rt τ ≠ 0 := by
  intro h
  simpa [h, τ.ne_zero] using rt_sq τ

lemma coe_S (τ : ℍ) : ((S • τ : ℍ) : ℂ) = -1/τ := by
  rw [UpperHalfPlane.modular_S_smul]
  simp [div_eq_mul_inv]

lemma coe_T (τ : ℍ) : ((T • τ : ℍ) : ℂ) = τ + 1 := by
  rw [UpperHalfPlane.modular_T_smul]
  simp [add_comm]

lemma j_S (τ : ℍ) (z : ℂ) :
    jacobiTheta₂ (z/τ) (S • τ : ℍ) =
      rt τ * e (z^2 / (2*τ)) * jacobiTheta₂ z τ := by
  rw [jacobiTheta₂_functional_equation z τ, coe_S]
  rw [← mul_assoc, ← rt]
  have ph : Complex.exp (-π * Complex.I * z^2 / τ) = e (-(z^2 / (2*τ))) :=
    congrArg Complex.exp (by ring)
  rw [ph, e_neg, mul_mul_mul_comm, one_div, mul_inv_cancel₀ (rt_ne _),
    mul_inv_cancel₀ (e_ne _), one_mul, one_mul]

lemma eta_ne (τ : ℍ) : ModularForm.eta τ ≠ 0 :=
  ModularForm.eta_ne_zero τ.2

open Complex in
lemma eta_S (τ : ℍ) :
    ModularForm.eta (S • τ : ℍ) = rt τ * ModularForm.eta τ := by
  rw [coe_S]
  have hlog : (-I * τ).log = (τ:ℂ).log - I.log := by
    rw [show -I * τ = cexp ((τ:ℂ).log - I.log) by
          rw [Complex.exp_sub, exp_log τ.ne_zero, exp_log I_ne_zero, div_eq_mul_inv,
            inv_I, mul_comm], log_exp]
    · rw [sub_im, log_im, log_im, arg_I]
      linarith [arg_nonneg_iff.mpr τ.2.le, Real.pi_pos]
    · rw [sub_im, log_im, log_im, arg_I]
      linarith [arg_le_pi τ, Real.pi_pos]
  have eq : rt τ = (τ:ℂ).sqrt / I.sqrt := by
    rw [rt, sqrt, sqrt, cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) τ.ne_zero),
      cpow_def_of_ne_zero τ.ne_zero, cpow_def_of_ne_zero I_ne_zero, hlog, sub_mul,
      Complex.exp_sub, one_div]
  rw [eq, div_eq_inv_mul _ I.sqrt, mul_assoc]
  exact ModularForm.eta_comp_eq_csqrt_I_inv τ.2

/-! ## Series conversions -/

lemma j_term (τ z : ℂ) (n : ℤ) :
    jacobiTheta₂_term n z τ = e (n*z + (n:ℂ)^2 * τ / 2) :=
  congrArg Complex.exp (by ring)

lemma theta_series (τ : ℍ) (z : ℂ) :
    HasSum (thetaTerm τ z)
      (e (τ/8 - (z+1/2)/2) * jacobiTheta₂ (z+1/2-τ/2) τ) := by
  rw [← (Equiv.addRight (-1)).hasSum_iff]
  refine ((hasSum_jacobiTheta₂_term _ τ.2).mul_left _).congr_fun fun n => ?_
  rw [Function.comp_apply, thetaTerm, Equiv.coe_addRight, j_term, ← e_add]
  push_cast
  exact congrArg e (by ring)

lemma theta_j (τ : ℍ) (z : ℂ) :
    theta τ z = e (τ/8 - (z+1/2)/2) * jacobiTheta₂ (z+1/2-τ/2) τ :=
  (theta_series τ z).tsum_eq

lemma hasSum_theta (τ z) : HasSum (thetaTerm τ z) (theta τ z) := by
  rw [theta_j]; exact theta_series ..

lemma even_series (τ : ℍ) (z : ℂ) (j : Bool) :
    HasSum (evenTerm τ z j)
      (e ((j.toNat:ℂ)^2 * τ/4 + j.toNat*z) *
       jacobiTheta₂ (2*z + j.toNat * τ) (2*τ)) := by
  have h : 0 < (2*(τ:ℂ)).im := by simpa using τ.2
  refine ((hasSum_jacobiTheta₂_term _ h).mul_left _).congr_fun fun n => ?_
  rw [evenTerm, j_term, ← e_add]
  exact congrArg e (by ring)

lemma even_j (τ : ℍ) (z : ℂ) (j : Bool) :
    even τ z j = e ((j.toNat:ℂ)^2 * τ/4 + j.toNat*z) *
       jacobiTheta₂ (2*z + j.toNat * τ) (2*τ) :=
  (even_series τ z j).tsum_eq

lemma hasSum_even (τ z j) : HasSum (evenTerm τ z j) (even τ z j) := by
  rw [even_j]; exact even_series ..

/-! ## Analytic dependence -/

lemma j_analytic {p : ℂ × ℂ} (h : 0 < p.2.im) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2) p := by
  apply Analytic.analyticAt_iff.mpr
  filter_upwards [(Complex.continuous_im.comp continuous_snd).continuousAt.eventually
    (lt_mem_nhds h)] with x hx
  exact (hasFDerivAt_jacobiTheta₂ _ hx).differentiableAt

section
variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X} {z t : X → ℂ}

lemma analytic_e (hz : AnalyticAt 𝕜 z x) :
    AnalyticAt 𝕜 (fun y => e (z y)) x :=
  (e_analytic _).restrictScalars.comp hz

lemma analytic_j (hz : AnalyticAt 𝕜 z x) (ht : AnalyticAt 𝕜 t x) (h : 0 < (t x).im) :
    AnalyticAt 𝕜 (fun y => jacobiTheta₂ (z y) (t y)) x :=
  (j_analytic (p := (z x, t x)) h).restrictScalars.comp
    (f := fun y => (z y,t y)) (hz.prod ht)

lemma analytic_eta {τ : X → ℍ} (hτ : AnalyticAt 𝕜 (fun y => (τ y : ℂ)) x) :
    AnalyticAt 𝕜 (fun y => ModularForm.eta (τ y)) x := by
  have h : AnalyticAt ℂ ModularForm.eta (τ x : ℂ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (τ x).2] with t ht
    exact ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet ht
  exact h.restrictScalars.comp (f := fun y => (τ y : ℂ)) hτ

variable {τ : X → ℍ}

lemma analytic_theta (hτ : AnalyticAt 𝕜 (fun y => (τ y : ℂ)) x) (hz : AnalyticAt 𝕜 z x) :
    AnalyticAt 𝕜 (fun y => theta (τ y) (z y)) x := by
  simp_rw [theta_j]
  exact (analytic_e (by fun_prop)).mul (analytic_j (by fun_prop) hτ (τ x).2)

lemma analytic_even (j : Bool) (hτ : AnalyticAt 𝕜 (fun y => (τ y : ℂ)) x)
    (hz : AnalyticAt 𝕜 z x) :
    AnalyticAt 𝕜 (fun y => even (τ y) (z y) j) x := by
  simp_rw [even_j]
  exact (analytic_e (by fun_prop)).mul
    (analytic_j (by fun_prop) (by fun_prop) (by simpa using (τ x).2))

end

lemma theta_holo (τ) : Differentiable ℂ (theta τ) :=
  fun _ => (analytic_theta analyticAt_const analyticAt_id).differentiableAt

/-! ## Basic transformations -/

-- cf. Siegel.thetaF_shift, here just the genus one series
lemma theta_shift (τ : ℍ) (z : ℂ) (a b : ℤ) :
    theta τ (z + (a + τ*b)) =
      e (-((b:ℂ)^2 * τ/2) - b*z + (a+b:ℂ)/2) * theta τ z := by
  rw [theta, theta, ← tsum_mul_left, ← (Equiv.addRight b).tsum_eq (fun n => _ * _)]
  refine tsum_congr fun n => ?_
  rw [thetaTerm, thetaTerm, ← e_add, Equiv.coe_addRight]
  exact e_eq_int (n*a-b) (by push_cast; ring)

lemma theta_add_one (τ : ℍ) (z : ℂ) : theta τ (z+1) = -theta τ z := by
  simpa [-one_div,e_half] using theta_shift τ z 1 0

lemma theta_add_tau (τ : ℍ) (z : ℂ) :
    theta τ (z + τ) = -e (-(τ/2)-z) * theta τ z := by
  simpa [e_flip] using theta_shift τ z 0 1

lemma theta_S (τ : ℍ) (z : ℂ) :
    theta (S • τ) (z/τ) =
      -Complex.I * rt τ * e (z^2 / (2*τ)) * theta τ z := by
  have nz := τ.ne_zero
  let w := z + 1/2 - τ/2
  have h : z/τ + 1/2 - (S • τ : ℍ)/2 = w/τ + 1 := by
    rw [coe_S]
    dsimp only [w]
    field_simp
    ring
  rw [theta_j, theta_j, h, jacobiTheta₂_add_left, j_S, coe_S]
  have eq : -1 / τ / 8 - (z/τ + 1/2) / 2 =
      -(1/4) + z^2/(2*τ) + (τ/8 - (z+1/2)/2) - w^2/(2*τ) := by
    dsimp only [w]
    field_simp
    ring
  rw [eq, e_sub, e_add, e_add, e_neg_quarter]
  dsimp only [w]
  field_simp [e_ne]

lemma theta_T (τ : ℍ) (z : ℂ) :
    theta (T • τ) z = e (1/8) * theta τ z := by
  rw [theta, theta, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [thetaTerm, coe_T, thetaTerm, ← e_add]
  obtain ⟨m,hm⟩ := Int.two_dvd_mul_add_one n
  apply e_eq_int m
  have h : (n:ℂ)*(n+1) = 2*m := by exact_mod_cast hm
  linear_combination h/2

lemma even_T (τ : ℍ) (z : ℂ) (j : Bool) :
    even (T • τ) z j = (if j then Complex.I else 1) * even τ z j := by
  have : (if j then Complex.I else 1) = e ((j.toNat:ℂ)^2/4) := by
    cases j <;> simp [-one_div,e_zero,e_quarter]
  rw [this, even, even, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [evenTerm, coe_T, evenTerm, ← e_add]
  exact e_eq_int (n*(n+j.toNat)) (by push_cast; ring)

/-! ## Binary Fourier splitting -/

-- Same splitting trick as PadicLogarithms.Gross.QuadraticUnary theta_split.
def parityPair : Bool × ℤ ≃ ℤ :=
  ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans (Equiv.prodComm ..)).trans
    (Int.divModEquiv 2).symm

lemma parity_pair (i : Bool) (n : ℤ) :
    parityPair (i,n) = 2*n + i.toNat := by
  rw [parityPair, Equiv.trans_apply, Int.divModEquiv_symm_apply, mul_comm]
  cases i <;> rfl

lemma sign_pair (i j : Bool) :
    (sign (i && j) : ℂ) = e (-(i.toNat:ℂ)*j.toNat / 2) := by
  cases i <;> cases j <;> simp [sign, e_zero]
  rw [neg_div, e_neg, e_half]; simp

lemma parity_split (τ : ℍ) (z : ℂ) (j : Bool) :
    jacobiTheta₂ (z - j.toNat/2) (τ/2) =
      ∑ i : Bool, even τ z i * sign (i && j) := by
  have h : 0 < ((τ:ℂ)/2).im := by simpa using τ.2
  apply HasSum.unique _ (hasSum_fintype _)
  refine (parityPair.hasSum_iff.mpr (hasSum_jacobiTheta₂_term _ h)).prod_fiberwise ?_
  intro i
  refine ((hasSum_even τ z i).mul_right _).congr_fun fun n => ?_
  rw [Function.comp_apply, parity_pair, j_term, evenTerm, sign_pair, ← e_add]
  exact e_eq_int (-(n*j.toNat)) (by push_cast; ring)

-- cf. factor_scale_ratio within the same Unary file.
/- Also like Mathlib.Analysis.SpecialFunctions.Pow.Complex for a portion
of the rw chain (treat as modified adaptation). Its notice:
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne, Sébastien Gouëzel,
  Rémy Degenne, David Loeffler
-/
open Complex in
lemma rt_scale {r : ℝ} (hr : 0 < r) (τ τ' : ℍ) (h : (τ':ℂ) = r*τ) :
    rt τ' = √r * rt τ := by
  rw [rt, rt, cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) τ'.ne_zero),
    cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) τ.ne_zero),
    h, mul_left_comm (-I), log_ofReal_mul hr (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) τ.ne_zero),
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, add_mul, Complex.exp_add, ofReal_exp]
  rw [ofReal_mul, ofReal_div, ofReal_one, ofReal_ofNat]

lemma even_S (τ : ℍ) (z : ℂ) (j : Bool) :
    even (S • τ) (z/τ) j =
      rt τ * e (z^2/τ) / √2 * ∑ i : Bool, even τ z i * sign (i && j) := by
  let v : ℍ := ⟨τ/2, by simpa using τ.2⟩
  have q : 2 * (-1 / (τ:ℂ)) = (S • v : ℍ) := by
    rw [coe_S, show (v:ℂ) = τ/2 from rfl]
    ring
  have d : 2 * (z/τ) + j.toNat*(-1/τ) = (z - j.toNat/2)/v := by
    rw [show (v:ℂ) = τ/2 from rfl]
    ring
  rw [even_j, coe_S, q, d, j_S, show (v:ℂ) = τ/2 from rfl, parity_split]
  have eq : (τ:ℂ) = ((2:ℝ):ℂ) * v := by
    rw [show (v:ℂ) = τ/2 from rfl, Complex.ofReal_ofNat]
    ring
  rw [rt_scale (by norm_num) v τ eq, ← mul_assoc, mul_left_comm (e _) (rt _), ← e_add,
    mul_assoc (√2:ℂ), mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))]
  congr 3
  ring

/-! ## DLMF convention dictionary -/

lemma theta_one (τ : ℍ) (z : ℂ) : HasSum
    (fun n : ℕ => 2 * (-1)^n * e ((n+1/2:ℂ)^2 * τ/2) *
      Complex.sin ((2*n+1:ℂ) * (π*z)))
    (-theta τ z) := by
  refine (hasSum_theta τ z).nat_add_neg_add_one.neg.congr_fun fun n => ?_
  simp only [thetaTerm]
  push_cast
  have trig : 2 * Complex.sin ((2*n+1:ℂ) * (π*z)) =
      (e (-((n+1/2:ℂ)*z)) - e ((n+1/2:ℂ)*z)) * e (1/4) := by
    rw [Complex.two_sin, e_quarter]
    unfold e
    ring_nf
  rw [mul_assoc, mul_assoc, mul_left_comm 2, mul_left_comm 2, trig]
  rw [sub_mul, mul_sub, mul_sub, ← e_half, ← e_nat_mul]
  simp only [← e_add]
  rw [neg_add_rev, ← sub_eq_add_neg, e_flip]
  congr 1
  · exact e_eq_int n (by push_cast; ring)
  · exact congrArg e (by ring)

lemma theta_at_zero (τ) : theta τ 0 = 0 := by
  simpa using (theta_one τ 0).tsum_eq.symm

lemma paired_term (τ : ℍ) (z x : ℂ) :
    2 * e (x^2 * τ) * Complex.cos ((2*x) * (2*π*z)) =
      e ((2*x)^2 * τ/4 + (2*x)*z) + e ((-(2*x))^2 * τ/4 + (-(2*x))*z) := by
  rw [mul_assoc, mul_left_comm, Complex.two_cos, mul_add]
  unfold e
  rw [← Complex.exp_add, ← Complex.exp_add]
  ring_nf

lemma theta_two (τ : ℍ) (z : ℂ) : HasSum
    (fun n : ℕ => 2 * e ((n+1/2:ℂ)^2 * τ) * Complex.cos ((2*n+1:ℂ) * (2*π*z)))
    (even τ z true) := by
  refine (hasSum_even τ z true).nat_add_neg_add_one.congr_fun fun n => ?_
  simp only [evenTerm, Bool.toNat_true]
  push_cast
  rw [show 2*(n:ℂ)+1 = 2*(n+1/2:ℂ) by ring,
    show 2*(-((n:ℂ)+1))+1 = -(2*(n+1/2:ℂ)) by ring, paired_term]

lemma theta_three (τ : ℍ) (z : ℂ) : HasSum
    (fun n : ℕ => 2 * e ((n+1:ℂ)^2 * τ) * Complex.cos ((2*(n+1):ℂ) * (2*π*z)))
    (even τ z false - 1) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_even τ z false).nat_add_neg
  have e0 : evenTerm τ z false 0 = 1 := by simp [evenTerm,e_zero]
  rw [Finset.sum_range_one, Nat.cast_zero, neg_zero, e0,
    ← sub_sub, add_sub_cancel_right] at h
  refine h.congr_fun fun n => ?_
  simp only [evenTerm, Bool.toNat_false, Nat.cast_zero, add_zero]
  push_cast
  rw [paired_term, mul_neg]

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
