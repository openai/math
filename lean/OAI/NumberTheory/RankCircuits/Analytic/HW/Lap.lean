module

public import OAI.NumberTheory.RankCircuits.Analytic.DirSeries
public import OAI.NumberTheory.RankCircuits.Window.Kernel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Window MeasureTheory Set Filter
open scoped Topology

def test (f : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ := Complex.exp (-s*x) * f x

def xlap (f : ℝ → ℝ) (s : ℂ) : ℂ := ∫ x in Ioi (0 : ℝ), test f s x

lemma xlap_real (f : ℝ → ℝ) (s : ℝ) : xlap f s = lap f s := by
  unfold xlap test lap
  rw [← integral_complex_ofReal]
  simp

lemma test_cont {f : ℝ → ℝ} (hf : Continuous f) (s : ℂ) : Continuous (test f s) := by
  unfold test; fun_prop

lemma test_norm (f : ℝ → ℝ) (s : ℂ) (x : ℝ) :
    ‖test f s x‖ = Real.exp (-s.re*x) * |f x| := by simp [test, Complex.norm_exp]


variable {f : ℝ → ℝ} {s : ℂ}

lemma sub_exp (hg : polyBound f) {a : ℝ} (ha : 0 < a) :
    ∃ B, 0 < B ∧ ∀ x, 0 ≤ x → |f x| ≤ B * Real.exp (a*x) := by
  obtain ⟨C,n,hC,h⟩ := hg
  refine ⟨C * (n.factorial / a^n * Real.exp a), by positivity, fun x hx => (h x hx).trans ?_⟩
  rw [mul_assoc, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, ← mul_pow,
    ← div_le_iff₀' (by positivity), show a+a*x=a*(1+x) by cash]
  exact Real.pow_div_factorial_le_exp _ (by positivity) _

lemma test_integrable (hf : Continuous f) (hg : polyBound f) (hs : 0 < s.re) :
    IntegrableOn (test f s) (Ioi (0 : ℝ)) := by
  obtain ⟨a, ha, ha'⟩ := exists_between hs
  obtain ⟨B, -, hB⟩ := sub_exp hg ha
  refine ((integrableOn_exp_mul_Ioi (sub_neg.mpr ha') 0).const_mul B).mono'
    (test_cont hf s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [test_norm, show (a-s.re)*x = -s.re*x+a*x by cash, Real.exp_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hB x (le_of_lt hx)) (Real.exp_pos _).le


lemma xlap_diff (hf : Continuous f) (hg : polyBound f) (hs : 0 < s.re) :
    DifferentiableAt ℂ (xlap f) s := by
  obtain ⟨a, ha, ha'⟩ := exists_between hs
  let g := fun x => -x * f x
  have hc : Continuous g := continuous_id.neg.mul hf
  have hpg : polyBound g := by
    obtain ⟨C,n,hC,h⟩ := hg
    refine ⟨C,n+1,hC,fun x hx => ?_⟩
    rw [pow_succ, ← mul_assoc, mul_comm (C*_)]
    rw [show g x = -x * f x from rfl, abs_mul, abs_neg, abs_of_nonneg hx]
    exact mul_le_mul (by cash) (h x hx) (abs_nonneg _) (by cash)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := test f) ((DirSeries.half_open a).mem_nhds ha')
    (.of_forall fun _ => (test_cont hf _).aestronglyMeasurable)
    (test_integrable hf hg hs) (F' := test g) (test_cont hc _).aestronglyMeasurable ?_
    (test_integrable hc hpg (s := (a : ℂ)) ha).norm ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    rw [test_norm, test_norm, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hz)) (le_of_lt hx))) (abs_nonneg _)
  · refine .of_forall fun x z _ => ?_
    unfold test
    refine (((hasDerivAt_id' z).neg.mul_const _).cexp.mul_const _).congr_deriv ?_
    simp [g]; ring


def boxR (a : ℝ) : ℝ := ∫ x in (0 : ℝ)..width, Real.exp (a*x)
def boxC (s : ℂ) : ℂ := ∫ x in (0 : ℝ)..width, Complex.exp (s*x)
def momentR (a : ℝ) := boxR a * boxR (-a)
def moment (s : ℂ) := boxC s * boxC (-s)

lemma tentMoment_eq : tentMoment = momentR (1/2) := by
  simp [tentMoment, momentR, boxR, intervalIntegral.integral_of_le width_pos.le,
    div_eq_mul_inv, mul_comm]

lemma moment_real (a : ℝ) : moment a = momentR a := by
  unfold moment momentR boxC boxR
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal]
  simp

lemma momentR_zero : momentR 0 = width^2 := by simp [momentR, boxR, sq]

lemma momentR_cont : Continuous momentR := by
  have : Continuous boxR :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by unfold Function.uncurry; fun_prop) _ _
  exact this.mul (this.comp continuous_id.neg)

lemma moment_cont : Continuous moment := by
  have : Continuous boxC :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by unfold Function.uncurry; fun_prop) _ _
  exact this.mul (this.comp continuous_id.neg)

lemma boxC_eq (hs : s ≠ 0) : boxC s = (Complex.exp (s*width) - 1) / s := by
  simp [boxC, integral_exp_mul_complex hs]


lemma boxC_regular (hs : s.re ≠ 0) : boxC s ≠ 0 ∧ DifferentiableAt ℂ boxC s := by
  have hne : s ≠ 0 := by contrapose! hs; simp [hs]
  constructor
  · rw [boxC_eq hne]
    refine div_ne_zero (sub_ne_zero.mpr (fun e => ?_)) hne
    have h := congrArg norm e
    simp [Complex.norm_exp, Real.exp_eq_one_iff, hs, width_pos.ne'] at h
  · have he : boxC =ᶠ[𝓝 s] fun z => (Complex.exp (z*width) - 1) / z :=
      (eventually_ne_nhds hne).mono fun z => boxC_eq
    exact (show DifferentiableAt ℂ (fun z => (Complex.exp (z*width) - 1) / z) s by fun_prop)
      |>.congr_of_eventuallyEq he

lemma moment_regular (hs : 0 < s.re) : moment s ≠ 0 ∧ DifferentiableAt ℂ moment s :=
  let h := boxC_regular hs.ne'
  let h' := boxC_regular (s := -s) (by simp [hs.ne'])
  ⟨mul_ne_zero h.1 h'.1, h.2.mul (h'.2.comp s differentiableAt_id.neg)⟩


def slice {E : Type*} [Zero E] (x y : ℝ) (c : E) (u : ℝ) : E :=
  if x + u - width < y ∧ y ≤ x + u then c else 0

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : ℝ) (c : E)

omit [NormedSpace ℝ E] in
lemma slice_eq : slice x y c = (Ico (y-x) (y-x+width)).indicator (fun _ => c) := by
  ext u
  unfold slice indicator
  split_ifs with h k k
  · rfl
  · rw [mem_Ico] at k; push Not at k; exact False.elim (by cash [k (by cash)])
  · rw [mem_Ico] at k; push Not at h; exact False.elim (by cash [h (by cash)])
  · rfl

omit [NormedSpace ℝ E] in
lemma slice_integrable : IntegrableOn (slice x y c) (Ico 0 width) := by
  rw [slice_eq]
  exact (integrable_const _).indicator measurableSet_Ico

lemma slice_integral [CompleteSpace E] :
    ∫ u in Ico 0 width, slice x y c u = tent (x-y) • c := by
  rw [slice_eq, setIntegral_indicator measurableSet_Ico, Ico_inter_Ico, setIntegral_const,
    Real.volume_real_Ico]
  congr 1
  cash unfold [tent]

end

private theorem int_slice {y u : ℝ} (hy : width < y) (hu : u ∈ Ico 0 width) :
    ∫ x in Ioi (0:ℝ), slice x y (Complex.exp (-s*x)) u =
      Complex.exp (-s*y) * boxC (-s) * Complex.exp (s*u) := by
  have e (x : ℝ) : slice x y (Complex.exp (-s*x)) u =
      (Ico (y-u) (y-u+width)).indicator (fun z : ℝ => Complex.exp (-s*z)) x := by
    have : slice x y (Complex.exp (-s*x)) u = slice u y (Complex.exp (-s*x)) x := by
      simp [slice, add_comm]
    rw [this, slice_eq]
    rfl
  have hsub : Ico (y-u) (y-u+width) ⊆ Ioi 0 := fun x hx =>
    show 0 < x by cash [hx.1, hu.2]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right hsub,
    integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right width_pos.le)]
  nth_rw 1 [← zero_add (y-u)]
  rw [add_comm (y-u) width, ← intervalIntegral.integral_comp_add_right, boxC,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma tent_lap (hs : 0 < s.re) {y : ℝ} (hy : width < y) :
    xlap (fun x => tent (x-y)) s = Complex.exp (-s*y) * moment s := by
  have e (x : ℝ) : test (fun x => tent (x-y)) s x =
      ∫ u in Ico 0 width, slice x y (Complex.exp (-s*x)) u := by
    rw [slice_integral, Complex.real_smul, test, mul_comm]
  unfold xlap
  simp_rw [e]
  rw [integral_integral_swap]
  · rw [setIntegral_congr_fun measurableSet_Ico (fun u hu => int_slice hy hu),
      integral_const_mul, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le width_pos.le]
    change Complex.exp _ * boxC (-s) * boxC s = _
    unfold moment
    ring
  · have hi := integrableOn_exp_mul_complex_Ioi (a := -s) (by simp [hs]) 0
    rw [show Function.uncurry (fun x => slice x y (Complex.exp (-s*x))) =
      ({p : ℝ × ℝ | p.1+p.2-width < y ∧ y ≤ p.1+p.2}.indicator
        (fun p => Complex.exp (-s*p.1))) by ext p; simp [Function.uncurry, slice, indicator]]
    apply (hi.comp_fst _).indicator
    rw [Set.ofPred_and]
    exact ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop)))

lemma tent_test_int (hs : 0 < s.re) (y : ℝ) :
    IntegrableOn (test (fun x => tent (x-y)) s) (Ioi 0) :=
  test_integrable (by unfold tent; fun_prop)
    ⟨width, 0, width_pos, fun x _ => by simp [abs_of_nonneg (tent_nonneg _), tent_le]⟩ hs

lemma tent_test_norm (hs : 0 < s.re) {y : ℝ} (hy : width < y) :
    (∫ x in Ioi 0, ‖test (fun x => tent (x-y)) s x‖) = Real.exp (-s.re*y) * momentR s.re := by
  simp_rw [test_norm, abs_of_nonneg (tent_nonneg _)]
  have h := tent_lap (s := (s.re:ℂ)) hs hy
  rw [xlap_real, moment_real] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

end OAI.NumberTheory.RankCircuits.HW
