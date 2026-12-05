module

public import OAI.Yamabe.Sobolev.HartleyDefs

namespace OAI

public section

noncomputable section

open Filter MeasureTheory Yamabe.Manifolds
open scoped Topology Real

namespace Yamabe.Sobolev

variable {ι : Type*} [Fintype ι]

open UnitAddTorus

@[fun_prop]
lemma continuous_cas (n : ι → ℤ) : Continuous (cas n) :=
  (Complex.continuous_re.comp (mFourier n).continuous).add
    (Complex.continuous_im.comp (mFourier n).continuous)

lemma mFourier_twrap (n : ι → ℤ) (x : ι → ℝ) :
    mFourier n (torusQuotient x) =
      Complex.exp ((2 * π * ∑ i, (n i : ℝ) * x i : ℝ) * Complex.I) := by
  simp only [mFourier, ContinuousMap.coe_mk, torusQuotient_apply, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma mFourier_addr (n : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp [mFourier, smul_add, AddCircle.toCircle_add, Finset.prod_mul_distrib]

lemma cas_twrap (n : ι → ℤ) (x : ι → ℝ) :
    cas n (torusQuotient x) =
      Real.cos (2 * π * ∑ i, (n i : ℝ) * x i) + Real.sin (2 * π * ∑ i, (n i : ℝ) * x i) := by
  rw [cas, mFourier_twrap,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma cas_add_twrap (n : ι → ℤ) (x : UnitAddTorus ι) (y : ι → ℝ) :
    cas n (x + torusQuotient y) =
      cas n x * Real.cos (2 * π * ∑ i, (n i : ℝ) * y i) +
      cas (-n) x * Real.sin (2 * π * ∑ i, (n i : ℝ) * y i) := by
  simp only [cas, mFourier_addr, mFourier_twrap, Complex.mul_re, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    mFourier_neg, Complex.conj_re, Complex.conj_im]
  ring

lemma abs_cas_le (n : ι → ℤ) (x : UnitAddTorus ι) : |cas n x| ≤ 2 := by
  obtain ⟨x,rfl⟩ := torusQuotient_surjective x
  rw [cas_twrap, show (2:ℝ)=1+1 by norm_num]
  exact (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _))

@[simp]
lemma cas_zero_freq (x : UnitAddTorus ι) : cas 0 x = 1 := by
  simp [cas, mFourier_zero]

@[simp]
lemma cas_zero_arg (n : ι → ℤ) : cas n 0 = 1 := by
  simpa using cas_twrap n 0

lemma cas_mul_cas (m n : ι → ℤ) (x : UnitAddTorus ι) :
    cas m x * cas n x =
      (cas (m-n) x + cas (n-m) x + cas (m+n) x - cas (-(m+n)) x) / 2 := by
  simp only [cas, sub_eq_add_neg, mFourier_add, mFourier_neg,
    Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im]
  ring

end Yamabe.Sobolev

end

end

end OAI
