module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Upper
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import OAI.NumberTheory.Transcendence.Geo.Analytic.Montel
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# The q-Pochhammer product and theta functions

Foundation for the theta-function approach here to elliptic functions,
quasi periods, and q-expansions.

We calculate log derivatives by simple recurrences. This is particularly
suited to q-expansions: holomorphy in both arguments together with a
finite number of recurrence steps determines any expansion through finite
order. For instance we do not need to produce power series in two variables
explicitly.

One of these derivatives evaluated on the diagonal is a Lambert series.

Our odd theta function is normalized to derivative one at zero. Its
log derivative `L` is the primitive of −℘−G₂; our proof also yields
q-series formulas for ℘ and ℘', and proves joint holomorphy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Filter Topology

section Joint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {x : F} {f : ℂ → ℂ → ℂ} {q a : ℂ}

/-- Jointly holomorphic near a given point. -/
def Joint (f : ℂ → ℂ → ℂ) (q a : ℂ) : Prop :=
  AnalyticAt ℂ (fun p => f p.1 p.2) (q,a)

lemma Joint.comp {g h : F → ℂ} (hf : Joint f (g x) (h x))
    (hg : AnalyticAt ℂ g x) (hh : AnalyticAt ℂ h x) :
    AnalyticAt ℂ (fun t => f (g t) (h t)) x :=
  AnalyticAt.comp (f := fun t => (g t, h t)) hf (hg.prod hh)

lemma Joint.slice (hf : Joint f q a) : AnalyticAt ℂ (f q) a :=
  hf.comp (g := fun _ => q) (h := id) analyticAt_const analyticAt_id

lemma Joint.deriv (hf : Joint f q a) : Joint (fun t => _root_.deriv (f t)) q a := by
  let ev : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ _ (0,1)
  unfold Joint at *
  refine ((ev.analyticAt _).comp hf.fderiv).congr ?_
  filter_upwards [hf.eventually_analyticAt] with p hp
  rcases p with ⟨y,z⟩
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))).deriv.symm

lemma Joint.transp (hf : Joint f q a) : Joint (Function.swap f) a q :=
  Joint.comp (g := Prod.snd) (h := Prod.fst) (x := (a,q)) hf analyticAt_snd analyticAt_fst

lemma Joint.ana (hf : Joint f q a) : AnalyticAt ℂ (fun p => f p.1 p.2) (q,a) := hf

end Joint

namespace Poch

def P (q a : ℂ) : ℂ := ∏' n : ℕ, (1 - a * q^n)

variable {q a : ℂ}

lemma P_joint (hq : ‖q‖ < 1) (a) : Joint P q a := by
  obtain ⟨r,hr,hr'⟩ := exists_between hq
  obtain ⟨C,hC⟩ := exists_gt ‖a‖
  let K := {p : ℂ × ℂ | ‖p.1‖ < r} ∩ {p | ‖p.2‖ < C}
  have ho : IsOpen K :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have h : HasProdLocallyUniformlyOn (fun n : ℕ => fun p : ℂ × ℂ => 1 + -(p.2 * p.1^n))
      (fun p => P p.1 p.2) K := by
    refine ((summable_geometric_of_lt_one ((norm_nonneg q).trans hr.le)
      hr').mul_left C).hasProdLocallyUniformlyOn_nat_one_add ho
        (.of_forall fun n p hp => ?_) (by fun_prop)
    rcases hp with ⟨hp,hp'⟩
    change ‖p.1‖ < r at hp
    change ‖p.2‖ < C at hp'
    rw [norm_neg, norm_mul, norm_pow]
    have := (norm_nonneg a).trans hC.le
    gcongr
  exact Analytic.analyticOnNhd_of_limit h (.of_forall (fun s => by
    dsimp
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact DifferentiableOn.mul (by fun_prop) ih)) ho _ ⟨hr,hC⟩

lemma P_prod (hq : ‖q‖ < 1) (a) : HasProd (fun n : ℕ => 1 - a*q^n) (P q a) :=
  (multipliable_one_add_of_summable
    (((summable_geometric_of_norm_lt_one hq).mul_left a).neg.norm)).hasProd

lemma P_rec (hq : ‖q‖ < 1) (a) : P q a = (1-a) * P q (a*q) := by
  have tail : HasProd (fun n : ℕ => 1 - a*q^(n+1)) (P q (a*q)) := by
    simpa only [pow_succ', mul_assoc] using P_prod hq (a*q)
  refine (P_prod hq a).unique ?_
  simpa using HasProd.zero_mul (f := fun n => 1-a*q^n) tail

lemma P_ne (hq : ‖q‖ < 1) (h : ∀ n : ℕ, a*q^n ≠ 1) : P q a ≠ 0 :=
  tprod_one_add_ne_zero_of_summable (fun n => sub_ne_zero.mpr (h n).symm)
    (((summable_geometric_of_norm_lt_one hq).mul_left a).neg.norm)

lemma unit_ne (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) : P q a ≠ 0 := by
  refine P_ne hq fun n => ne_of_apply_ne norm ?_
  rw [norm_mul, norm_pow, norm_one]
  exact ((mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha).ne

@[simp] lemma P_zero (q) : P q 0 = 1 := by simp [P]

lemma zero_P (a) : P 0 a = 1-a := by rw [P_rec (by simp)]; simp

def H (q a : ℂ) : ℂ := -a * deriv (P q) a / P q a
def R (q a : ℂ) : ℂ := a * deriv (H q) a
def S (q a : ℂ) : ℂ := a * deriv (R q) a

def r (a : ℂ) : ℂ := a / (1-a)^2
def s (a : ℂ) : ℂ := a*(1+a) / (1-a)^3

lemma H_joint (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : Joint H q a :=
  (analyticAt_snd.neg.mul (P_joint hq _).deriv.ana).div (P_joint hq _).ana ha

lemma R_joint (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : Joint R q a :=
  analyticAt_snd.mul (H_joint hq ha).deriv.ana

lemma S_joint (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : Joint S q a :=
  analyticAt_snd.mul (R_joint hq ha).deriv.ana

@[simp] lemma R_zero (q) : R q 0 = 0 := zero_mul _
@[simp] lemma S_zero (q) : S q 0 = 0 := zero_mul _

lemma ne_next (hq : ‖q‖ < 1) (ha : P q a ≠ 0) :
    1-a ≠ 0 ∧ P q (a*q) ≠ 0 := by
  rw [P_rec hq] at ha
  exact mul_ne_zero_iff.mp ha

private lemma step {f : ℂ → ℂ} (h : AnalyticAt ℂ f (a*q)) :
    HasDerivAt (fun x => f (x*q)) (deriv f (a*q)*q) a :=
  h.differentiableAt.hasDerivAt.comp (h := fun x => x*q) a
    (by simpa using (hasDerivAt_id' a).mul_const q)

lemma H_rec (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : H q a = a / (1-a) + H q (a*q) := by
  obtain ⟨hna,hn⟩ := ne_next hq ha
  have d := (((hasDerivAt_id' a).const_sub 1).mul (step (P_joint hq (a*q)).slice))
  rw [H, H, (d.congr_of_eventuallyEq (.of_forall (P_rec hq))).deriv, P_rec hq a]
  field_simp
  ring

lemma R_rec (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : R q a = r a + R q (a*q) := by
  obtain ⟨hna,hn⟩ := ne_next hq ha
  have d := (((hasDerivAt_id' a).div ((hasDerivAt_id' a).const_sub 1) hna).add
    (step (H_joint hq hn).slice))
  have e : H q =ᶠ[𝓝 a] fun t => t / (1-t) + H q (t*q) :=
    ((P_joint hq a).slice.continuousAt.eventually_ne ha).mono (fun _ => H_rec hq)
  rw [R, R, r, (d.congr_of_eventuallyEq e).deriv]
  ring

lemma S_rec (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : S q a = s a + S q (a*q) := by
  obtain ⟨hna,hn⟩ := ne_next hq ha
  have d := (((hasDerivAt_id' a).div (((hasDerivAt_id' a).const_sub 1).pow 2)
    (pow_ne_zero _ hna)).add (step (R_joint hq hn).slice))
  have e : R q =ᶠ[𝓝 a] fun t => r t + R q (t*q) :=
    ((P_joint hq a).slice.continuousAt.eventually_ne ha).mono (fun _ => R_rec hq)
  rw [S, S, s, (d.congr_of_eventuallyEq e).deriv]
  norm_num
  field_simp
  ring

lemma r_double (ha : 1-a ≠ 0) (hb : 1+a ≠ 0) : r a + r (-a) = 4 * r (a^2) := by
  unfold r
  rw [sub_neg_eq_add, show 1-a^2 = (1-a)*(1+a) by ring]
  field_simp
  ring

lemma R_zero_q (ha : 1-a ≠ 0) : R 0 a = r a := by
  rw [R_rec (by simp) (by rwa [zero_P]), mul_zero, R_zero, add_zero]

lemma S_zero_q (ha : 1-a ≠ 0) : S 0 a = s a := by
  rw [S_rec (by simp) (by rwa [zero_P]), mul_zero, S_zero, add_zero]

open EisensteinSeries
open scoped ArithmeticFunction.sigma

lemma r_tsum (ha : ‖a‖ < 1) : ∑' c : ℕ+, ((c:ℕ):ℂ) * a^(c:ℕ) = r a := by
  rw [r, ← tsum_coe_mul_geometric_of_norm_lt_one ha,
    tsum_pnat_eq_tsum_succ (f := fun c => ((c:ℕ):ℂ) * a^c),
    (hasSum_coe_mul_geometric_of_norm_lt_one ha).summable.tsum_eq_zero_add]
  simp

/-- The diagonal value. -/
lemma R_diag (hq : ‖q‖ < 1) :
    R q q = ∑' n : ℕ+, ((σ 1 (n:ℕ):ℕ):ℂ) * q^(n:ℕ) := by
  let g (n : ℕ) := ∑' c : ℕ+, ((c:ℕ):ℂ)^1 * q^(n*(c:ℕ))
  let f (n : ℕ) := R q (q^(n+1))
  have hs : Summable (fun n => g (n+1)) :=
    summable_pnat_iff_summable_succ.mp (summable_prod_mul_pow 1 hq).prod
  have hg n : g (n+1) = f n - f (n+1) := by
    have hn : ‖q^(n+1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    simp only [g, pow_one, pow_mul, f]
    rw [r_tsum hn, R_rec hq (unit_ne hq hn), ← pow_succ, add_sub_cancel_right]
  have hf : Tendsto f atTop (𝓝 0) := by
    rw [← R_zero q]
    exact (R_joint hq (by simp)).slice.continuousAt.tendsto.comp
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1))
  rw [← tsum_prod_pow_eq_tsum_sigma 1 hq]
  change R q q = ∑' n : ℕ+, g n
  rw [tsum_pnat_eq_tsum_succ]
  refine tendsto_nhds_unique ?_ hs.hasSum.tendsto_sum_nat
  simp_rw [hg, Finset.sum_range_sub']
  rw [show R q q = f 0 - 0 by simp [f]]
  exact tendsto_const_nhds.sub hf

end Poch

/-! ### Theta -/

open UpperHalfPlane Poch

local notation "ω" => tatePeriod
attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-- Odd theta function, derivative one. -/
def theta (t z : ℂ) :=
  ex (-(z/2)) * P (ex t) (ex z) * P (ex t) (ex (t-z)) / (-ω * P (ex t) (ex t)^2)

variable {τ : ℍ} {z : ℂ}

lemma P_diagne (τ : ℍ) : P (ex τ) (ex τ) ≠ 0 :=
  unit_ne (ex_lt τ) (ex_lt τ)

lemma theta_den (τ : ℍ) : -ω * P (ex τ) (ex τ)^2 ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr tatePeriod_ne_zero) (pow_ne_zero _ (P_diagne τ))

@[local fun_prop] lemma anaP {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : F} {g h : F → ℂ} (hg : AnalyticAt ℂ g x) (hh : AnalyticAt ℂ h x) (hn : ‖g x‖ < 1) :
    AnalyticAt ℂ (fun t => P (g t) (h t)) x :=
  (P_joint hn _).comp hg hh

lemma joint_theta (τ : ℍ) (z) : Joint theta τ z := by
  unfold Joint theta
  fun_prop (disch := first | exact ex_lt τ | exact theta_den τ)

private lemma theta_odd_exp (τ : ℍ) (z : ℂ) : theta τ z =
    (ex (-(z/2)) - ex (z/2)) * (P (ex τ) (ex (τ+z)) * P (ex τ) (ex (τ-z))) /
      (-ω * P (ex τ) (ex τ)^2) := by
  rw [theta, P_rec (ex_lt τ) (ex z), mul_comm (ex z), ← ex_add,
    ← mul_assoc, mul_one_sub, ← ex_add, show -(z/2)+z = z/2 by ring, mul_assoc]

lemma theta_neg (τ : ℍ) (z) : theta τ (-z) = -theta τ z := by
  rw [theta_odd_exp τ (-z), theta_odd_exp τ z, neg_div, neg_neg, sub_neg_eq_add,
    ← sub_eq_add_neg]
  ring

lemma theta_zero (τ : ℍ) : theta τ 0 = 0 := by rw [theta_odd_exp]; simp

lemma theta_one (τ : ℍ) (z) : theta τ (z+1) = -theta τ z := by
  rw [theta, theta, ← sub_sub, ex_sub _ 1, ex_one, div_one, ex_add, ex_one, mul_one,
    add_div, neg_add, ex_add, ex_neg (1/2), ex_half]
  ring

lemma theta_tau (τ : ℍ) (z) :
    theta τ (z+τ) = -ex (-(τ/2) - z) * theta τ z := by
  rw [neg_mul, ← mul_neg, ← theta_neg]
  unfold theta
  rw [show (τ:ℂ)-(z+τ) = -z by ring, sub_neg_eq_add, add_comm (τ:ℂ) z,
    show -((z+τ)/2) = (-(τ/2) - z) + -(-z/2) by ring, ex_add]
  ring

lemma P_nonzero (h : z ∉ lat τ) : P (ex τ) (ex z) ≠ 0 := by
  refine P_ne (ex_lt τ) fun n e => h ?_
  rw [← ex_nat, ← ex_add, ex_eq_one] at e
  obtain ⟨m,e⟩ := e
  refine mem_lat.mpr ⟨-(n:ℤ), m, ?_⟩
  push_cast
  rw [← e]
  ring

lemma reflected_off (h : z ∉ lat τ) : (τ:ℂ)-z ∉ lat τ := by
  intro e
  exact h (by simpa using (lat τ).sub_mem (tau_mem τ) e)

lemma theta_ne (h : z ∉ lat τ) : theta τ z ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (ex_ne _) (P_nonzero h))
    (P_nonzero (reflected_off h))) (theta_den τ)

lemma theta_zero_iff (τ : ℍ) (z) : theta τ z = 0 ↔ z ∈ lat τ := by
  refine ⟨fun h => by_contradiction fun hz => theta_ne hz h, fun hz => ?_⟩
  let f := fun z => theta τ z = 0
  have h₁ : Function.Periodic f 1 := fun w => propext (by simp [f,theta_one])
  have hτ : Function.Periodic f τ := fun w => propext (by simp [f,theta_tau])
  obtain ⟨a,b,rfl⟩ := mem_lat.mp hz
  simpa [f] using Eq.mpr (((hτ.zsmul a).add_period (h₁.zsmul b)) 0) (theta_zero τ)

/-- Theta divided by z, regularized. -/
def thetaUnit (t z : ℂ) :=
  ex (-(z/2)) * dslope ex 0 z * P (ex t) (ex (t+z)) * P (ex t) (ex (t-z)) /
    (ω * P (ex t) (ex t)^2)

lemma theta_factor (τ : ℍ) (z) : theta τ z = z * thetaUnit τ z := by
  rw [theta, thetaUnit, P_rec (ex_lt τ) (ex z), mul_comm (ex z), ← ex_add, neg_mul, div_neg]
  have e := sub_smul_dslope ex 0 z
  rw [sub_zero, smul_eq_mul, ex_zero] at e
  rw [← neg_sub, ← e]
  ring

lemma thetaUnit_zero (τ : ℍ) : thetaUnit τ 0 = 1 := by
  have := P_diagne τ
  simp [thetaUnit, (ex_deriv 0).deriv]
  field_simp

lemma ana_dslope {f : ℂ → ℂ} (h : AnalyticAt ℂ f z) : AnalyticAt ℂ (dslope f z) z :=
  let ⟨_,hp⟩ := h; ⟨_,hp.has_fpower_series_dslope_fslope⟩

lemma joint_thetaUnit (τ : ℍ) : Joint thetaUnit τ 0 := by
  have : AnalyticAt ℂ (fun p : ℂ × ℂ => dslope ex 0 p.2) (τ,0) :=
    (ana_dslope (ex_ana _)).comp (f := Prod.snd) (x := ((τ:ℂ),0)) analyticAt_snd
  unfold Joint thetaUnit
  fun_prop (disch := first | exact ex_lt τ | exact mul_ne_zero tatePeriod_ne_zero (pow_ne_zero _ (P_diagne τ)))

lemma deriv_theta_zero (τ : ℍ) : HasDerivAt (theta τ) 1 0 := by
  rw [show theta τ = _ from funext (theta_factor τ)]
  simpa [thetaUnit_zero] using!
    (hasDerivAt_id' (0 : ℂ)).mul (joint_thetaUnit τ).slice.differentiableAt.hasDerivAt

/-- Log derivative L in variable z. -/
def L (t z : ℂ) := deriv (theta t) z / theta t z

lemma L_joint (h : z ∉ lat τ) : Joint L τ z :=
  (joint_theta τ z).deriv.ana.div (joint_theta τ z).ana (theta_ne h)

lemma deriv_theta (h : z ∉ lat τ) :
    HasDerivAt (theta τ) (L τ z * theta τ z) z := by
  rw [L, div_mul_cancel₀ _ (theta_ne h)]
  exact (joint_theta τ z).slice.differentiableAt.hasDerivAt

lemma off_add (h : z ∉ lat τ) {w} (hw : w ∈ lat τ) : z+w ∉ lat τ :=
  fun e => h (by simpa using (lat τ).sub_mem e hw)

lemma off_neg (h : z ∉ lat τ) : -z ∉ lat τ := by simpa

lemma L_one (h : z ∉ lat τ) : L τ (z+1) = L τ z := by
  have d₁ := (deriv_theta (off_add h (one_lat τ))).comp_add_const z 1
  have e := d₁.unique ((deriv_theta h).neg.congr_of_eventuallyEq (.of_forall (theta_one τ)))
  rw [theta_one, mul_neg, neg_inj] at e
  exact mul_right_cancel₀ (theta_ne h) e

lemma L_tau (h : z ∉ lat τ) : L τ (z+τ) = L τ z - ω := by
  have d₁ := (deriv_theta (off_add h (tau_mem τ))).comp_add_const z τ
  have d₂ := ((ex_deriv _).comp z ((hasDerivAt_id' z).const_sub (-((τ:ℂ)/2)))).neg.mul
    (deriv_theta h)
  have e := d₁.unique (d₂.congr_of_eventuallyEq (.of_forall (theta_tau τ)))
  apply mul_right_cancel₀ (theta_ne (off_add h (tau_mem τ)))
  rw [e, theta_tau]
  simp only [Function.comp_apply, Pi.neg_apply]
  ring

lemma L_neg (h : z ∉ lat τ) : L τ (-z) = - L τ z := by
  have d := (deriv_theta (off_neg h)).comp (h := Neg.neg) z (hasDerivAt_id' z).neg
  have e := d.unique ((deriv_theta h).neg.congr_of_eventuallyEq (.of_forall (theta_neg τ)))
  apply mul_right_cancel₀ (theta_ne h)
  rwa [theta_neg, mul_neg_one, mul_neg, neg_neg, ← neg_mul] at e

/-- Regularization at zero. -/
def L0 (t z : ℂ) := deriv (thetaUnit t) z / thetaUnit t z

lemma L0_joint (τ : ℍ) : Joint L0 τ 0 :=
  (joint_thetaUnit τ).deriv.ana.div (joint_thetaUnit τ).ana (by simp [thetaUnit_zero])

lemma L_regular (h : z ∉ lat τ) : L τ z = 1/z + L0 τ z := by
  have hne := theta_ne h
  rw [theta_factor] at hne
  obtain ⟨hz,hu⟩ := mul_ne_zero_iff.mp hne
  have d : DifferentiableAt ℂ (thetaUnit τ) z := by
    refine ((joint_theta τ z).slice.differentiableAt.div differentiableAt_id hz).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hz] with t ht
    exact ((div_eq_iff ht).mpr (by rw [theta_factor, mul_comm])).symm
  have e := (deriv_theta h).unique (((hasDerivAt_id' z).mul d.hasDerivAt).congr_of_eventuallyEq
    (.of_forall (theta_factor τ)))
  rw [theta_factor] at e
  unfold L0
  field_simp
  linear_combination e

lemma L0_zero (τ : ℍ) : L0 τ 0 = 0 := by
  have he : (fun z => L0 τ (-z)) =ᶠ[𝓝[≠] 0] fun z => - L0 τ z := by
    filter_upwards [punct_off (stdPair τ) 0] with z hz
    have h := L_neg hz
    rw [L_regular (off_neg hz), L_regular hz, div_neg] at h
    linear_combination h
  have hc := (L0_joint τ).slice.continuousAt
  have hg : ContinuousAt (fun z => L0 τ (-z)) 0 :=
    ContinuousAt.comp (g := L0 τ) (f := Neg.neg) (by simpa) (by fun_prop)
  have e := (fill_apply hg).symm.trans (fill_of_eq hc.neg he)
  simpa [CharZero.eq_neg_self_iff] using e

lemma L0_ana (h : z ∉ lat τ) : AnalyticAt ℂ (L0 τ) z := by
  have hz : z ≠ 0 := fun e => h (e ▸ (lat τ).zero_mem)
  refine ((L_joint h).slice.sub ((analyticAt_const (v := (1 : ℂ))).div analyticAt_id hz)).congr ?_
  filter_upwards [off_lat h] with x hx
  exact sub_eq_iff_eq_add'.mpr (L_regular hx)

lemma deriv_L_reg (h : z ∉ lat τ) :
    deriv (L τ) z = - (1/z^2) + deriv (L0 τ) z := by
  have hz : z ≠ 0 := fun e => h (e ▸ (lat τ).zero_mem)
  have d := (((hasDerivAt_const z (1:ℂ)).div (hasDerivAt_id' z) hz).add
    (L0_ana h).differentiableAt.hasDerivAt)
  simpa [div_eq_mul_inv] using (d.congr_of_eventuallyEq
    (show L τ =ᶠ[𝓝 z] _ from (off_lat h).mono fun _ => L_regular)).deriv

open PeriodPair

/-- The defect of L as primitive of −℘. We identify it with G₂ below. -/
def eta (t : ℂ) := - deriv (L0 t) 0

lemma deriv_L_defect (hz : z ∉ lat τ) :
    -deriv (L τ) z - ℘[stdPair τ] z = eta τ := by
  let f x := -deriv (L τ) x - ℘[stdPair τ] x
  have hd x (hx : x ∉ lat τ) := (L_joint hx).slice.differentiableAt.hasDerivAt
  have hp w c (hw : w ∈ lat τ)
      (he : ∀ x, x ∉ lat τ → L τ (x+w) = L τ x - c) :
      Per f w := by
    intro y
    filter_upwards [punct_off (stdPair τ) y] with x hx
    have e := ((hd _ (off_add hx hw)).comp_add_const x w).unique
      (((hd x hx).sub_const c).congr_of_eventuallyEq ((off_lat hx).mono he))
    simp [f,e, per_X hw x]
  have hτ := hp τ ω (tau_mem τ) fun _ => L_tau
  have h1 := hp 1 0 (one_lat τ) fun _ h => by rw [sub_zero, L_one h]
  have ha x (hx : x ∉ lat τ) : AnalyticAt ℂ f x :=
    (L_joint hx).slice.deriv.neg.sub (ana_X hx)
  let g x := -deriv (L0 τ) x - (stdPair τ).weierstrassPExcept 0 x
  have hg : AnalyticAt ℂ g 0 :=
    (L0_joint τ).slice.deriv.neg.sub ((stdPair τ).analyticAt_weierstrassPExcept _)
  have he : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [punct_off (stdPair τ) 0] with x hx
    dsimp only [f,g]
    rw [deriv_L_reg hx, expand_X]
    ring
  have e := elliptic_const (stdPair τ) hτ h1 (ext_lattice (L:=stdPair τ) hτ h1
    ⟨_,hg,he⟩ (fun x hx => .analytic (ha x hx))) z 0
  rw [fill_apply (ha z hz).continuousAt, fill_of_eq hg.continuousAt he] at e
  simpa only [f,g, eta, weierstrassPExcept_zero, sub_zero] using e

private lemma dP (h : z ∉ lat τ) : HasDerivAt (fun w => P (ex τ) (ex w))
    (-ω * H (ex τ) (ex z) * P (ex τ) (ex z)) z := by
  convert! ((P_joint (ex_lt τ) (ex z)).slice.differentiableAt.hasDerivAt.comp
    (h := ex) z (ex_deriv z)) using 1
  unfold H
  have := P_nonzero h
  field_simp

lemma L_formula (h : z ∉ lat τ) :
    L τ z = ω * (-1/2 - H (ex τ) (ex z) + H (ex τ) (ex (τ-z))) := by
  have d := ((((ex_deriv _).comp z ((hasDerivAt_id' z).div_const 2).neg).mul (dP h)).mul
    ((dP (reflected_off h)).comp z ((hasDerivAt_id' z).const_sub (τ:ℂ)))).div_const
      (-ω * P (ex τ) (ex τ)^2)
  apply mul_right_cancel₀ (theta_ne h)
  rw [(deriv_theta h).unique d]
  simp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply, theta]
  ring

private lemma dH (h : z ∉ lat τ) :
    HasDerivAt (fun w => H (ex τ) (ex w)) (ω * R (ex τ) (ex z)) z := by
  convert! (((H_joint (ex_lt τ) (P_nonzero h)).slice.differentiableAt.hasDerivAt).comp
    (h := ex) z (ex_deriv z)) using 1
  unfold R; ring

lemma X_formula (h : z ∉ lat τ) : ℘[stdPair τ] z =
    ω^2 * (R (ex τ) (ex z) + R (ex τ) (ex (τ-z))) - eta τ := by
  have d := (((dH h).const_sub (-1/2)).add
    ((dH (reflected_off h)).comp z ((hasDerivAt_id' z).const_sub (τ:ℂ)))).const_mul ω
  have d' := (d.congr_of_eventuallyEq
    (show L τ =ᶠ[𝓝 z] _ from (off_lat h).mono fun _ => L_formula)).deriv
  rw [← deriv_L_defect h, d']
  ring

private lemma dR (h : z ∉ lat τ) :
    HasDerivAt (fun w => R (ex τ) (ex w)) (ω * S (ex τ) (ex z)) z := by
  convert! (((R_joint (ex_lt τ) (P_nonzero h)).slice.differentiableAt.hasDerivAt).comp
    (h := ex) z (ex_deriv z)) using 1
  unfold S; ring

lemma Y_formula (h : z ∉ lat τ) : ℘'[stdPair τ] z =
    ω^3 * (S (ex τ) (ex z) - S (ex τ) (ex (τ-z))) := by
  have d := (((dR h).add ((dR (reflected_off h)).comp z
    ((hasDerivAt_id' z).const_sub (τ:ℂ)))).const_mul (ω^2)).sub_const (eta τ)
  rw [(deriv_X h).unique (d.congr_of_eventuallyEq ((off_lat h).mono fun _ => X_formula))]
  ring

lemma eta_diag (τ : ℍ) : eta τ = ω^2 * (-1/12 + 2 * R (ex τ) (ex τ)) := by
  -- The regular part of ω² r(ex z) at zero. It exists by X_formula.
  let f z := (stdPair τ).weierstrassPExcept 0 z + eta τ -
    ω^2 * (R (ex τ) (ex (z+τ)) + R (ex τ) (ex (τ-z)))
  have hc : ContinuousAt f 0 := by
    have hR (g : ℂ → ℂ) (hg : ContinuousAt g 0) (he : g 0 = τ) :
        ContinuousAt (fun t => R (ex τ) (ex (g t))) 0 :=
      ContinuousAt.comp (g := R (ex τ)) (f := fun t => ex (g t))
        (by simpa [he] using (R_joint (ex_lt τ) (P_diagne τ)).slice.continuousAt)
        ((ex_ana _).continuousAt.comp hg)
    exact (((stdPair τ).analyticAt_weierstrassPExcept 0).continuousAt.add
      continuousAt_const).sub (continuousAt_const.mul
        ((hR _ (by fun_prop) (by simp)).add (hR _ (by fun_prop) (by simp))))
  have hf z (h : z ∉ lat τ) : f z = ω^2 * r (ex z) - 1/z^2 := by
    dsimp [f]
    have e := X_formula h
    rw [expand_X, R_rec (ex_lt τ) (P_nonzero h), ← ex_add] at e
    linear_combination e
  -- Compute by duplication.
  have hd : ContinuousAt (fun z => r (-ex z)) 0 := by
    have := (ex_ana 0).continuousAt
    unfold r
    fun_prop (disch := norm_num)
  have hd₂ := punct_inj (f := (2*·)) (x := 0) (by fun_prop)
    (mul_right_injective₀ (by norm_num))
  have hn : ∀ᶠ z in 𝓝[≠] 0, 1 + ex z ≠ 0 :=
    (((ex_ana 0).continuousAt.const_add 1).eventually_ne (by norm_num)).filter_mono
      nhdsWithin_le_nhds
  have e : (fun z => f z + ω^2*r (-ex z)) =ᶠ[𝓝[≠] 0] fun z => 4*f (2*z) := by
    filter_upwards [punct_off (stdPair τ) 0, hn,
      hd₂.eventually (punct_off (stdPair τ) _)] with z h hne h2
    rw [hf z h, hf _ h2, two_mul z, ex_add, ← sq, ← two_mul z, mul_pow]
    have ha := (ne_next (ex_lt τ) (P_nonzero h)).1
    linear_combination ω^2 * r_double ha hne
  have hj : ContinuousAt (fun z => f (2*z)) 0 := ContinuousAt.comp
    (g := f) (f := (2*·)) (by simpa) (by fun_prop)
  have v := (fill_apply (hc.add (hd.const_mul (ω^2)))).symm.trans
    (fill_of_eq (hj.const_mul 4) e)
  norm_num [f, r] at v
  linear_combination -v/3

open EisensteinSeries

lemma eta_E2 (τ : ℍ) : eta τ = -(ω^2) * E2 τ / 12 := by
  rw [eta_diag, R_diag (ex_lt τ), E2_eq_tsum_cexp, ex, tatePeriod]
  ring

lemma eta_G2 (τ : ℍ) : eta τ = G2 τ := by
  rw [eta_diag, R_diag (ex_lt τ), G2_eq_tsum_cexp, riemannZeta_two, tate_sq, ex, tatePeriod]
  ring

lemma ana_eta (τ : ℍ) : AnalyticAt ℂ eta (τ:ℂ) :=
  ((L0_joint τ).deriv.transp.slice).neg

/-! ### Joint holomorphy of ℘ -/

lemma nearby_tau (τ : ℍ) : ∀ᶠ t : ℂ in 𝓝 (τ:ℂ), ∃ τ' : ℍ, t = τ' :=
  (eventually_mem_set.mpr
    (isOpen_upperHalfPlaneSet.mem_nhds τ.2)).mono fun t ht => ⟨⟨t,ht⟩, rfl⟩

lemma nearby_off (h : z ∉ lat τ) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 ((τ:ℂ), z), ∃ t : ℍ, p.1 = t ∧ p.2 ∉ lat t := by
  filter_upwards [continuousAt_fst.eventually (nearby_tau τ),
    (joint_theta τ z).ana.continuousAt.eventually_ne (theta_ne h)]
    with ⟨t,x⟩ ht he
  change ∃ t' : ℍ, t = t' at ht
  obtain ⟨t,rfl⟩ := ht
  exact ⟨t, rfl, (theta_zero_iff _ _).not.mp he⟩

lemma nearby_lat (τ : ℍ) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 ((τ:ℂ), 0), ∃ t : ℍ, p.1 = t ∧ (p.2 ∈ lat t → p.2 = 0) := by
  filter_upwards [continuousAt_fst.eventually (nearby_tau τ),
    (joint_thetaUnit τ).ana.continuousAt.eventually_ne (show _ ≠ 0 by simp [thetaUnit_zero])]
    with ⟨t,x⟩ ht he
  change ∃ t' : ℍ, t = t' at ht
  obtain ⟨t,rfl⟩ := ht
  refine ⟨t, rfl, fun h => ?_⟩
  have := (theta_zero_iff _ _).mpr h
  rw [theta_factor] at this
  exact (mul_eq_zero.mp this).resolve_right he

lemma X_joint (h : z ∉ lat τ) :
    Joint (fun t => ℘[stdPair (ofComplex t)]) τ z := by
  refine ((L_joint h).deriv.ana.neg.sub ((ana_eta τ).comp
    (f := Prod.fst) (x := ((τ:ℂ),z)) analyticAt_fst)).congr ?_
  filter_upwards [nearby_off h] with ⟨t,x⟩ ht
  obtain ⟨s,e,hx⟩ := ht
  change t = s at e
  subst t
  simp [← deriv_L_defect hx]

lemma Y_joint (h : z ∉ lat τ) :
    Joint (fun t => ℘'[stdPair (ofComplex t)]) τ z := by
  simpa using (X_joint h).deriv

lemma X0_joint (τ : ℍ) :
    Joint (fun t => (stdPair (ofComplex t)).weierstrassPExcept 0) τ 0 := by
  refine ((L0_joint τ).deriv.ana.neg.sub ((ana_eta τ).comp
    (f := Prod.fst) (x := ((τ:ℂ),(0:ℂ))) analyticAt_fst)).congr ?_
  filter_upwards [nearby_lat τ] with ⟨t,x⟩ ht
  obtain ⟨s,e,hx⟩ := ht
  change t = s at e
  subst t
  by_cases h : x ∈ lat s
  · obtain rfl : x = 0 := hx h
    simp [eta]
  · have e := deriv_L_defect h
    rw [deriv_L_reg h, expand_X] at e
    simp
    linear_combination e

lemma Y0_joint (τ : ℍ) :
    Joint (fun t => (stdPair (ofComplex t)).derivWeierstrassPExcept 0) τ 0 := by
  refine (X0_joint τ).deriv.ana.congr ?_
  filter_upwards [nearby_lat τ] with ⟨t,x⟩ ht
  obtain ⟨s,e,hx⟩ := ht
  change t = s at e
  subst t
  simp
  exact ((stdPair s).eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0)
    (fun h => h.2 (hx h.1))

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
