module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ThetaSeries
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LeadingTerms
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theta
import OAI.NumberTheory.Transcendence.PeriodRelations.KugaSato.Siegel
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import all OAI.NumberTheory.Transcendence.IteratedPeriods.ModularInvariant

-- To access one of its private lemmas (vanishing of a modular invariant)

/-!
# Jacobi triple product and addition

Compare the product form to the sum form. Both have the same elliptic
transformation and a zero at 0, so, for fixed parameter, Liouville
uniqueness gives proportionality. They also have identical modular
behavior, so we just have to find the scalar at the cusp. Conveniently
a half-period sample matches up with `jacobiTheta` for which we already
have such an estimate.

Also: consequences for Siegel functions, and the addition identity of
§F9 via splitting a double sum according to parity.
-/

@[expose] public section
noncomputable section

open Metric Filter Set ModularGroup
open scoped Matrix MatrixGroups Topology UpperHalfPlane Real

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic hiding theta theta_one eta
open Poch hiding S
open ModularForm
local notation "θ" => OAI.NumberTheory.Transcendence.MixedTate.Elliptic.theta
local notation "I" => Complex.I

open Modularity.CM.Θ (rt rt_sq)

/-! ## Uniqueness

Adapted from PeriodRelations.KugaSato.Siegel (`theta_S` uniqueness proof).
-/

lemma theta_unique (τ : ℍ) {a c : ℂ}
    (ha : θ τ a ≠ 0) (hc : theta τ a = c * θ τ a) :
    theta τ = fun z => c * θ τ z := by
  let H := fun w => theta τ w / θ τ w
  have p1 : Per H 1 := Per.of_periodic fun w => by
    dsimp only [H]
    rw [theta_add_one, OAI.NumberTheory.Transcendence.MixedTate.Elliptic.theta_one, neg_div_neg_eq]
  have p2 : Per H τ := Per.of_periodic fun w => by
    dsimp only [H]
    rw [theta_add_tau, theta_tau]
    exact mul_div_mul_left _ _ (neg_ne_zero.mpr (e_ne _))
  have ha0 : ExtHol H 0 := by
    have d : AnalyticAt ℂ (dslope (theta τ) 0) 0 :=
      ((Complex.differentiableOn_dslope univ_mem).mpr
        (theta_holo τ).differentiableOn).analyticAt univ_mem
    refine ⟨_, d.div (joint_thetaUnit τ).slice (by simp [thetaUnit_zero]), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    dsimp [H]
    have h := sub_smul_dslope (theta τ) 0 w
    rw [sub_zero, smul_eq_mul, theta_at_zero, sub_zero] at h
    rw [theta_factor, ← h, mul_div_mul_left _ _ hw]
  have hhol (w) (hw : θ τ w ≠ 0) : AnalyticAt ℂ H w :=
    ((theta_holo τ).analyticAt w).div (joint_theta _ _).slice hw
  have hx := ext_lattice (L := stdPair τ) p2 p1 ha0
    (fun w hw => ExtHol.analytic (hhol w (theta_ne hw)))
  refine AnalyticOnNhd.eq_of_eventuallyEq
    (fun w _ => (theta_holo τ).analyticAt w)
    (fun w _ => analyticAt_const.mul (joint_theta _ _).slice) (z₀ := a) ?_
  filter_upwards [(joint_theta τ a).slice.continuousAt.eventually_ne ha] with w hw
  refine (div_eq_iff hw).mp ?_
  change H w = _
  rw [← fill_apply (hhol w hw).continuousAt, elliptic_const (stdPair τ) p2 p1 hx w a,
    fill_apply (hhol a ha).continuousAt]
  exact (div_eq_iff ha).mpr hc

/-! ## Product theta -/

-- cf. PeriodRelations.KugaSato.Siegel `discr`
lemma eta_P (τ : ℍ) : eta τ = e (τ/24) * P (e τ) (e τ) := by
  rw [eta, ← e_q, Complex.ofReal_ofNat, ← (P_prod (e_lt τ) _).tprod_eq]
  refine congrArg (_ * ·) (tprod_congr fun n => ?_)
  rw [eta_q_eq_pow, pow_succ']
  rfl

def flare (τ : ℍ) : ℂ := I * tatePeriod * eta τ ^ 3

lemma flare_ne (τ) : flare τ ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero tatePeriod_ne_zero)
  (pow_ne_zero _ (eta_ne _))

private def flame (τ : ℍ) (z : ℂ) : ℂ := flare τ * θ τ z

private lemma flame_P (τ : ℍ) (z : ℂ) :
    flame τ z =
      e (τ/8 - z/2 - 1/4) * P (e τ) (e τ) * P (e τ) (e z) * P (e τ) (e (τ-z)) := by
  rw [flame, flare, eta_P, OAI.NumberTheory.Transcendence.MixedTate.Elliptic.theta, show ex = e from rfl,
    show (τ:ℂ)/8 - z/2 - 1/4 = ((3 : ℕ):ℂ)*(τ/24) + -(z/2) + -(1/4) by push_cast; ring,
    e_add, e_add, e_nat_mul, e_neg_quarter]
  have : P (e τ) (e τ) ≠ 0 := P_diagne τ
  field_simp [tatePeriod_ne_zero]

private lemma flame_S (τ : ℍ) (z : ℂ) :
    flame (S • τ) (z/τ) =
      -I * rt τ * e (z^2 / (2*τ)) * flame τ z := by
  rw [flame, flame, flare, flare, eta_S, OAI.NumberTheory.Transcendence.PeriodRelations.KugaSato.Siegel.theta_S, show ex = e from rfl,
    mul_pow, pow_succ (rt τ) 2, rt_sq]
  field_simp [τ.ne_zero]

private lemma flame_T (τ : ℍ) (z : ℂ) :
    flame (T • τ) z = e (1/8) * flame τ z := by
  rw [flame_P, flame_P, coe_T, e_add, e_one, mul_one, add_sub_right_comm, e_add, e_one, mul_one,
    show ((τ:ℂ)+1)/8 - z/2 - 1/4 = 1/8 + (τ/8 - z/2 - 1/4) by ring,
    e_add]
  ring

/-! ## The ratio, using a sample at a half period -/

private def star (τ : ℂ) := τ/2 - 1/2

private def denom (τ : ℂ) := P (e τ) (e τ) * P (e τ) (e (star τ)) ^ 2

private def ratio (τ : ℂ) := jacobiTheta τ / denom τ

private lemma denom_ne (τ : ℍ) : denom τ ≠ 0 := by
  have h : 0 < (star τ).im := by simpa [star] using τ.2
  exact mul_ne_zero (P_diagne τ) (pow_ne_zero _ (unit_ne (e_lt τ) (e_lt ⟨_,h⟩)))

private lemma flame_sample (τ : ℍ) :
    flame τ (star τ) = e (-(τ/8)) * denom τ := by
  have h : e (τ-star τ) = e (star τ) := e_eq_int 1 (by unfold star; push_cast; ring)
  rw [flame_P, h, show (τ:ℂ)/8 - star τ/2 - 1/4 = -(τ/8) by unfold star; ring, denom]
  ring

private lemma sample_ne (τ : ℍ) : flame τ (star τ) ≠ 0 := by
  rw [flame_sample]; exact mul_ne_zero (e_ne _) (denom_ne _)

private lemma theta_sample (τ : ℍ) :
    theta τ (star τ) = ratio τ * flame τ (star τ) := by
  rw [flame_sample, ratio, mul_comm (e _), ← mul_assoc, div_mul_cancel₀ _ (denom_ne _),
    theta_j, star, sub_add_cancel, sub_self, jacobiTheta_eq_jacobiTheta₂]
  ring_nf

private lemma ratio_spec (τ : ℍ) (z) : theta τ z = ratio τ * flame τ z := by
  rw [flame, ← mul_assoc]
  exact congrFun (theta_unique τ (right_ne_zero_of_mul (sample_ne τ))
    (by rw [mul_assoc]; exact theta_sample _)) z

private lemma ratio_invariant (g : SL(2, ℤ)) :
    ∀ τ : ℍ, ratio (g • τ : ℍ) = ratio τ := by
  induction g using Modularity.CM.Θ.generate with
  | s =>
    intro τ
    have h := ratio_spec (S • τ) (star τ / τ)
    rw [theta_S, flame_S, ratio_spec τ, mul_left_comm _ (ratio _)] at h
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr Complex.I_ne_zero) (rt_ne _)) (e_ne _)) (sample_ne _)) h.symm
  | t =>
    intro τ
    have h := ratio_spec (T • τ) (star τ)
    rw [theta_T, flame_T, ratio_spec τ, mul_left_comm _ (ratio _)] at h
    exact mul_right_cancel₀ (mul_ne_zero (e_ne _) (sample_ne _)) h.symm
  | mul hx hy => intro τ; rw [mul_smul, hx, hy]

private lemma ratio_diff (τ : ℍ) : DifferentiableAt ℂ ratio τ := by
  refine (differentiableAt_jacobiTheta τ.2).div ?_ (denom_ne τ)
  apply AnalyticAt.differentiableAt
  have h : AnalyticAt ℂ (fun z => e (star z)) τ := analytic_e (by unfold star; fun_prop)
  exact ((P_joint (e_lt τ) _).comp (e_analytic _) (e_analytic _)).mul
    (((P_joint (e_lt τ) _).comp (e_analytic _) h).pow _)

section
open UpperHalfPlane

lemma e_lim_div {h : ℝ} (hh : 0 < h) :
    Tendsto (fun τ : ℍ => e (τ/h)) atImInfty (𝓝 0) := by
  simp_rw [e_q]
  exact qParam_tendsto_atImInfty hh

lemma e_lim : Tendsto (fun τ : ℍ => e τ) atImInfty (𝓝 0) := by
  simpa using e_lim_div one_pos

lemma P_lim {x : ℍ → ℂ} {a} (hx : Tendsto x atImInfty (𝓝 a)) :
    Tendsto (fun τ : ℍ => P (e τ) (x τ)) atImInfty (𝓝 (1-a)) := by
  rw [← zero_P]
  exact (P_joint (by simp : ‖(0 : ℂ)‖ < 1) a).ana.continuousAt.tendsto.comp
    (e_lim.prodMk_nhds hx)

private lemma ratio_lim : Tendsto (fun τ : ℍ => ratio τ) atImInfty (𝓝 1) := by
  have x : Tendsto (fun τ : ℍ => e (star τ)) atImInfty (𝓝 0) := by
    simp_rw [star, e_sub]
    simpa using (e_lim_div (show (0 : ℝ) < 2 by norm_num)).div_const (e (1/2))
  have d : Tendsto (fun τ : ℍ => denom τ) atImInfty (𝓝 1) := by
    simpa [denom] using (P_lim e_lim).mul ((P_lim x).pow 2)
  have j : Tendsto jacobiTheta (comap Complex.im atTop) (𝓝 1) :=
    tendsto_sub_nhds_zero_iff.mp (isBigO_at_im_infty_jacobiTheta_sub_one.trans_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_comap.const_mul_atTop_of_neg
        (neg_lt_zero.mpr Real.pi_pos))))
  rw [← div_one (1 : ℂ)]
  exact (j.comp (tendsto_comap_iff.mpr tendsto_comap)).div d one_ne_zero

private lemma ratio_one (τ : ℍ) : ratio τ = 1 := by
  suffices h : (fun τ : ℍ => ratio τ - 1) = 0 from sub_eq_zero.mp (congrFun h τ)
  refine OAI.NumberTheory.Transcendence.IteratedPeriods.holomorphic_invariant_vanishing
    ⟨?_,fun g t => congrArg (· - 1) (ratio_invariant g t)⟩
    (tendsto_sub_nhds_zero_iff.mpr ratio_lim)
  intro t
  refine ((ratio_diff t).sub_const 1).congr_of_eventuallyEq ?_
  exact (eventuallyEq_coe_comp_ofComplex t.2).fun_comp (fun z => ratio z - 1)

end

/-! ## Results -/

lemma theta_bridge (τ : ℍ) (z) : theta τ z = flare τ * θ τ z := by
  rw [ratio_spec, ratio_one, one_mul, flame]

lemma triple_product (τ : ℍ) (z) :
    theta τ z =
      e (τ/8 - z/2 - 1/4) * P (e τ) (e τ) * P (e τ) (e z) * P (e τ) (e (τ-z)) := by
  rw [theta_bridge, ← flame, flame_P]

lemma siegelFactor_P {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    HasProd (siegelFactor q x) (P q (x*q) * P q (q/x)) := by
  refine ((P_prod hq _).mul (P_prod hq _)).congr_fun fun n => ?_
  rw [siegelFactor, pow_succ, div_eq_mul_inv]; ring

lemma siegel_prod (τ : ℍ) (v) : Multipliable (siegelFactor (e τ) (e (Z τ v))) :=
  (siegelFactor_P (e_lt _) _).multipliable

lemma siegel_P (τ : ℍ) (v) :
    siegel τ v = -e ((secondBernoulli (v true):ℂ) * τ / 2 + v false * (v true - 1:ℂ) / 2) *
      P (e τ) (e (Z τ v)) * P (e τ) (e (τ-Z τ v)) := by
  rw [P_rec (e_lt _) (e (Z τ v)), siegel, (siegelFactor_P (e_lt _) _).tprod_eq, e_sub]
  ring

lemma odd_eq (τ : ℍ) (v) : oddNorm τ v = I * siegel τ v := by
  rw [oddNorm, div_eq_iff (eta_ne _), triple_product, eta_P, siegel_P]
  have ph :
      (v true:ℂ) * Z τ v / 2 + (τ/8 - Z τ v/2 - 1/4) =
      -(1/4) + ((secondBernoulli (v true):ℂ) * τ/2 + v false * (v true - 1:ℂ) / 2) + τ/24 := by
    unfold secondBernoulli Z
    push_cast; ring
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← e_add, ph, e_add, e_add, e_neg_quarter]
  ring

lemma theta_zero (τ : ℍ) (z) : theta τ z = 0 ↔ ∃ v, z = Z τ (inc v) := by
  rw [theta_bridge, mul_eq_zero, or_iff_right (flare_ne _), theta_zero_iff, mem_lat]
  constructor
  · rintro ⟨a,b,rfl⟩
    refine ⟨fun i => if i then a else b, ?_⟩
    simp [inc, Z, mul_comm, add_comm]
  · rintro ⟨v,rfl⟩
    exact ⟨v true, v false, by simp [inc,Z,mul_comm,add_comm]⟩

lemma theta_deriv_zero (τ : ℍ) : HasDerivAt (theta τ) (flare τ) 0 := by
  rw [show theta τ = _ from funext (theta_bridge τ)]
  simpa using (deriv_theta_zero τ).const_mul (flare τ)

lemma theta_neg (τ : ℍ) (z : ℂ) : theta τ (-z) = -theta τ z := by
  rw [theta_bridge, OAI.NumberTheory.Transcendence.MixedTate.Elliptic.theta_neg, mul_neg, theta_bridge]

lemma theta_deriv {τ z} (h : theta τ z = 0) : ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (theta τ) d z := by
  obtain ⟨v,hv⟩ := (theta_zero τ z).mp h
  simp only [Z, inc, Complex.ofReal_intCast] at hv
  let p (w : ℂ) := e (-((v true:ℂ)^2 * τ/2) - v true*w + (v false+v true:ℂ)/2)
  have a : AnalyticAt ℂ p 0 := analytic_e (by fun_prop)
  have d : HasDerivAt (fun w => theta τ (w+z)) (p 0 * flare τ) 0 := by
    have d := a.differentiableAt.hasDerivAt.mul (theta_deriv_zero τ)
    rw [theta_at_zero, mul_zero, zero_add] at d
    rw [hv]
    exact d.congr_of_eventuallyEq (.of_forall fun w => theta_shift ..)
  refine ⟨p 0 * flare τ, mul_ne_zero (e_ne _) (flare_ne _), ?_⟩
  rw [← zero_add z]
  have ha := (theta_holo τ (0 + z)).hasDerivAt
  rw [d.unique (ha.comp_add_const 0 z)]
  exact ha

/-! ## The addition identity of §F9 -/

lemma half_pair :
    BijOn (fun (n,m) => ((n+m-1)/2,(n-m-1)/2))
      {i : ℤ × ℤ | Odd (i.1+i.2)} univ := by
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · rintro ⟨n,m⟩ ⟨k,hk⟩ ⟨n',m'⟩ ⟨l,hl⟩ h
    simp only [Prod.mk.injEq] at *
    omega
  · rintro ⟨s,t⟩ -
    exact ⟨(s+t+1,s-t), ⟨s, by dsimp; omega⟩, by simp only [Prod.mk.injEq]; omega⟩

lemma half_term (τ : ℍ) (z u : ℂ) (n m : ℤ) (h : Odd (n+m)) :
    let s := (n+m-1)/2
    let t := (n-m-1)/2
    n + m = 2*s+1 ∧ n - m = 2*t+1 ∧
    (-1:ℂ)^n * e ((n:ℂ)^2 * τ/4 + (n:ℂ) * (z+u)) *
        e ((m:ℂ)^2 * τ/4 + (m:ℂ) * (z-u)) =
      thetaTerm τ (2*z) s * thetaTerm τ (2*u) t := by
  intro s t
  obtain ⟨k,hk⟩ := h
  refine ⟨by omega, by omega, ?_⟩
  rw [thetaTerm, thetaTerm, ← e_half, ← e_int_mul, ← e_add, ← e_add, ← e_add,
    show n = s+t+1 by omega, show m = s-t by omega]
  exact congrArg e (by push_cast; ring)

private def pick (v : Bool × ℤ × ℤ) : ℤ × ℤ :=
  (parityPair (v.1,v.2.1), parityPair (!v.1,v.2.2))

private lemma pick_bij : BijOn pick univ {i | Odd (i.1 + i.2)} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨j,n,m⟩ -
    refine ⟨n+m, ?_⟩
    cases j <;> simp [pick,parity_pair] <;> omega
  · rintro ⟨j,n,m⟩ - ⟨j',n',m'⟩ - h
    simp [pick] at h
    obtain ⟨⟨rfl,rfl⟩,-,rfl⟩ := h
    rfl
  · rintro ⟨n,m⟩ ⟨k,h⟩
    obtain ⟨⟨i,a⟩,rfl⟩ := parityPair.surjective n
    obtain ⟨⟨j,b⟩,rfl⟩ := parityPair.surjective m
    have : j = !i := by
      cases i <;> cases j <;> first | rfl | simp [parity_pair] at h; omega
    subst j
    exact ⟨(i,a,b), trivial,rfl⟩

lemma pair_sums {f g : ℤ → ℂ} {x y} (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun i : ℤ × ℤ => f i.1 * g i.2) (x*y) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

private lemma half_pick (i : ThetaPairIndex) : halfForward i =
    (((pick i).1 + (pick i).2 - 1)/2, ((pick i).1 - (pick i).2 - 1)/2) := by
  simp only [pick,parity_pair,halfForward]

lemma half_bij : Function.Bijective halfForward := by
  rw [show halfForward = _ from funext half_pick]
  exact bijOn_univ.mp (half_pair.comp pick_bij)

lemma half_original (τ z u j n m) :
    sign j * (evenTerm τ (z+u) j n * evenTerm τ (z-u) (!j) m) =
      thetaTerm τ (2*z) (halfForward (j,n,m)).1 *
      thetaTerm τ (2*u) (halfForward (j,n,m)).2 := by
  have h := (half_term τ z u _ _ (pick_bij.mapsTo (mem_univ (j,n,m)))).2.2
  rw [half_pick,← h]
  simp only [pick,parity_pair,evenTerm,mul_assoc]
  push_cast
  congr 1
  rw [zpow_add₀ (by norm_num),zpow_mul]
  cases j <;> norm_num [sign]

lemma addition (τ z u) :
    even τ (z+u) false * even τ (z-u) true -
    even τ (z+u) true * even τ (z-u) false = theta τ (2*z) * theta τ (2*u) := by
  let E := Equiv.ofBijective _ half_bij
  have h := E.hasSum_iff.mpr (pair_sums (hasSum_theta τ (2*z)) (hasSum_theta τ (2*u)))
  let F j := (sign j : ℂ) * (even τ (z+u) j * even τ (z-u) !j)
  trans ∑ j, F j
  · simp [F,sign]; ring
  refine (hasSum_fintype F).unique (h.prod_fiberwise fun j => ?_)
  refine ((pair_sums (hasSum_even τ (z+u) j) (hasSum_even τ (z-u) !j)).mul_left _).congr_fun ?_
  rintro ⟨n,m⟩
  exact (half_original τ z u j n m).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
