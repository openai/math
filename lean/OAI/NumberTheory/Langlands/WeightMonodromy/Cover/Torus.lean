module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Covering a torus by a sum of segments

Suffices to bound finite tails of a Fourier series: see `covers_of_tail`.
Part of a uniform cube lemma used in §7 of P7.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Cover

open Set Filter MeasureTheory UnitAddTorus

/-- The factor in the Fourier transform from one segment. -/
def factor (a : ℝ) : ℂ :=
  ∫ x in Ioc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * a * (x : ℂ))

local notation "ν" => (volume.restrict (Ioc (0 : ℝ) 1))

local instance : IsProbabilityMeasure ν := by
  constructor
  simp

lemma norm_factor_le (a : ℝ) : ‖factor a‖ ≤ 1 := by
  unfold factor
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
  exact Eventually.of_forall fun x => by simp [Complex.norm_exp]

lemma norm_factor_mul_le (a : ℝ) : ‖factor a‖ * |a| ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  have h : (2 * Real.pi * Complex.I * a : ℂ) ≠ 0 := by
    simp [ha, Real.pi_ne_zero]
  rw [factor, ← intervalIntegral.integral_of_le zero_le_one,
      integral_exp_mul_complex h, norm_div, div_mul_eq_mul_div,
      div_le_one (norm_pos_iff.mpr h)]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le ..) (abs_nonneg a)).trans ?_
  simp [Complex.norm_exp, abs_of_pos Real.pi_pos]
  have : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  gcongr
  linarith

variable {d e : Type*} [Fintype d] [Fintype e]

omit [Fintype d] in
/-- Send real parameters to the corresponding sum of multiples in a torus. -/
def path (v : e → d → ℝ) (t : e → ℝ) : UnitAddTorus d :=
  fun i => ↑(∑ j, t j * v j i)

omit [Fintype d] in
@[fun_prop]
lemma continuous_path (v : e → d → ℝ) : Continuous (path v) :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (by fun_prop)

lemma char_add (k : d → ℤ) (x y : UnitAddTorus d) :
    mFourier k (x + y) = mFourier k x * mFourier k y := by
  simp [mFourier, fourier_apply, smul_add, AddCircle.toCircle_add, Finset.prod_mul_distrib]

lemma char_norm (k : d → ℤ) (x : UnitAddTorus d) : ‖mFourier k x‖ = 1 := by
  simp [mFourier, fourier_apply]

variable (v : e → d → ℝ)

def coeff (k : d → ℤ) : ℂ := ∏ j, factor (∑ i, k i * v j i)

lemma path_eval (k : d → ℤ) (t : e → ℝ) :
    mFourier k (path v t) =
    ∏ j, Complex.exp (2 * Real.pi * Complex.I * (↑(∑ i, k i * v j i : ℝ) : ℂ) * t j) := by
  simp only [mFourier, ContinuousMap.coe_mk, path, fourier_coe_apply,
    Complex.ofReal_one, div_one, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr! 2
  ring

local notation "η" => Measure.pi (fun _ : e => ν)
local notation "μ" => Measure.pi (fun _ : d => AddCircle.haarAddCircle (T := 1))

lemma coeff_path (k : d → ℤ) :
    coeff v k = ∫ t, mFourier k (path v t) ∂η := by
  simp_rw [path_eval]
  exact (integral_fintype_prod_eq_prod («μ» := fun _ => ν) (fun j (x : ℝ) =>
    Complex.exp (2 * Real.pi * Complex.I * (↑(∑ i, k i * v j i : ℝ) : ℂ) * x))).symm

lemma coeff_zero : coeff v 0 = 1 := by
  simp [coeff_path, mFourier_zero]

def avg (F : C(UnitAddTorus d, ℂ)) : C(UnitAddTorus d, ℂ) where
  toFun x := ∫ t, F (x + path v t) ∂η
  continuous_toFun := continuous_of_dominated
    (fun x => Continuous.aestronglyMeasurable (by fun_prop))
    (fun x => Eventually.of_forall fun t => F.norm_coe_le_norm _)
    (integrable_const ‖F‖)
    (Eventually.of_forall fun t => by fun_prop)

lemma coeff_avg (F : C(UnitAddTorus d, ℂ)) (k : d → ℤ) :
    mFourierCoeff (avg v F) k = coeff v k * mFourierCoeff F k := by
  change (∫ x, mFourier (-k) x * ∫ t, F (x + path v t) ∂η ∂μ) =
    coeff v k * (∫ x, mFourier (-k) x * F x ∂μ)
  conv_lhs => simp only [← integral_const_mul]
  rw [integral_integral_swap, coeff_path, ← integral_mul_const]
  · congr 1
    ext1 t
    rw [← integral_add_right_eq_self (fun x => mFourier (-k) x * F x) (path v t),
      ← integral_const_mul]
    congr 1
    ext1 x
    rw [char_add, mul_comm (mFourier (-k) x) (mFourier (-k) (path _ _)),
      mul_assoc (mFourier (-k) (path _ _)), ← mul_assoc, ← mFourier_add,
      add_neg_cancel, mFourier_zero, ContinuousMap.one_apply, one_mul]
  · refine (integrable_const ‖F‖).mono' ?_ ?_
    · exact Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)
    · refine Eventually.of_forall fun p => ?_
      rw [Function.uncurry_apply_pair, norm_mul, char_norm, one_mul]
      exact F.norm_coe_le_norm _

lemma nonzero_of_tail (g : C(UnitAddTorus d, ℂ))
    (h : 0 < ‖mFourierCoeff g 0‖)
    (h' : ∀ s : Finset (d → ℤ), 0 ∉ s →
      ∑ k ∈ s, ‖mFourierCoeff g k‖ ≤ ‖mFourierCoeff g 0‖ / 2)
    (x : UnitAddTorus d) : g x ≠ 0 := by
  classical
  have hs : Summable (mFourierCoeff g) := by
    apply Summable.of_norm
    refine summable_of_sum_le (c := ‖mFourierCoeff g 0‖ * 2) (fun _ => norm_nonneg _) fun s => ?_
    by_cases h0 : 0 ∈ s
    · rw [← Finset.add_sum_erase _ _ h0]
      linarith [h' (s.erase 0) (by simp)]
    · linarith [h' s h0]
  have hi := hasSum_mFourier_series_apply_of_summable hs x
  refine norm_pos_iff.mp ((half_pos h).trans_le (ge_of_tendsto hi.norm ?_))
  filter_upwards [eventually_finset_mem_atTop (0 : d → ℤ)] with s h0
  rw [← Finset.add_sum_erase _ _ h0]
  rw [← sub_neg_eq_add]
  refine le_trans ?_ (norm_sub_norm_le ..)
  rw [norm_neg]
  rw [norm_smul, char_norm, mul_one, le_sub_comm, sub_half]
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_smul, char_norm, mul_one] using h' (s.erase 0) (by simp)

/-- The sum of the segments covers the torus if the mass of nonprincipal
Fourier modes is bounded by 1/2. -/
theorem covers_of_tail
    (tail : ∀ s : Finset (d → ℤ), 0 ∉ s → ∑ k ∈ s, ‖coeff v k‖ ≤ 1 / 2)
    (x : UnitAddTorus d) : ∃ t, (∀ j, t j ∈ Icc (0 : ℝ) 1) ∧ path v t = x := by
  by_contra! h
  let box : Set (e → ℝ) := univ.pi (fun _ => Icc 0 1)
  have hc : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hd : Disjoint (path v '' box) {x} := disjoint_singleton_right.mpr (by
    rintro ⟨t, ht, he⟩
    exact h t (mem_univ_pi.mp ht) he)
  obtain ⟨f, hf0, hf1, hfb⟩ := exists_continuous_zero_one_of_isClosed
    (hc.image (continuous_path v)).isClosed isClosed_singleton hd
  let F : C(UnitAddTorus d, ℂ) := ⟨fun z => f z, by fun_prop⟩
  have hpos : 0 < ∫ z, f z ∂μ := integral_pos_of_integrable_nonneg_nonzero
    f.continuous (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun z => (hfb z).1) (show f x ≠ 0 from (hf1 rfl).trans_ne one_ne_zero)
  have hzero : ‖mFourierCoeff (avg v F) 0‖ = ∫ z, f z ∂μ := by
    rw [coeff_avg, coeff_zero, one_mul]
    change ‖∫ z, mFourier (-0) z • (f z : ℂ) ∂μ‖ = _
    simp [mFourier_zero, integral_complex_ofReal, abs_of_pos hpos]
  apply nonzero_of_tail (avg v F) (hzero.symm ▸ hpos) _ 0
  · have hae : ∀ᵐ t ∂η, ∀ j, t j ∈ Ioc (0 : ℝ) 1 :=
      ae_all_iff.mpr fun j =>
        (measurePreserving_eval (fun _ => ν) j).quasiMeasurePreserving.ae
          (ae_restrict_mem measurableSet_Ioc)
    apply integral_eq_zero_of_ae
    filter_upwards [hae] with t ht
    change (f (0 + path v t) : ℂ) = 0
    rw [zero_add, hf0 (mem_image_of_mem _ (mem_univ_pi.mpr (fun j =>
      Ioc_subset_Icc_self (ht j))))]
    simp
  · intro s hs
    rw [hzero, div_eq_inv_mul, ← one_div]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (tail s hs) hpos.le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [coeff_avg, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change ‖∫ z, mFourier (-k) z • (f z : ℂ) ∂μ‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (Eventually.of_forall fun z => show
        ‖mFourier (-k) z • (f z : ℂ)‖ = f z by
      rw [norm_smul, char_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hfb z).1, one_mul])

end OAI.NumberTheory.Langlands.WeightMonodromy.Cover
