module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-!
# Arithmetic deformation interface

Paper 6 bridge-to-boost interface. Arrays (tensor coordinates) are here treated simply
as families of polynomials. The high prediction `D` and low models `X` are in *base*
coordinates, i.e. after the respective changes of variables to the common base.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Boost

open MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {I τ V : Type*}

/--
An arithmetic family `H` with controlled height, close in the chosen inclusion to `D`
and close, through each `σ` and low view `t`, to some member of the indicated model class.
Heights use one simultaneous algebraic denominator `d` (log-budgets for it and for
the archimedean sizes of the family, separately).
-/
structure ArithApprox (views : (qbar →+* ℂ) → τ → Prop)
    (model : τ → (I → MvPolynomial V ℂ) → Prop)
    (height precision : ℝ) (D : I → MvPolynomial V ℂ)
    (d : qbar) (H : I → MvPolynomial V qbar) : Prop where
  ne : d ≠ 0
  integral_den : IsIntegral ℤ d
  house_den : ∀ σ : qbar →+* ℂ, ‖σ d‖ ≤ Real.exp height
  integral : ∀ i a, IsIntegral ℤ (d * coeff a (H i))
  house : ∀ (σ : qbar →+* ℂ) i, ‖map σ (H i)‖ ≤ Real.exp height
  high : ∀ i, ‖map (algebraMap qbar ℂ) (H i) - D i‖ ≤ Real.exp (-precision)
  low : ∀ σ t, views σ t → ∃ X, model t X ∧
    ∀ i, ‖map σ (H i) - X i‖ ≤ Real.exp (-precision)

/--
`T` occurs at zero in a polynomial deformation whose values on the unit circle have
arithmetic approximations.
-/
def Deform (views : (qbar →+* ℂ) → τ → Prop) (model : τ → (I → MvPolynomial V ℂ) → Prop)
    (height precision : ℝ) (T : I → MvPolynomial V ℂ) : Prop :=
  ∃ D : I → Polynomial (MvPolynomial V ℂ), (∀ i, (D i).eval 0 = T i) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∃ d H,
      ArithApprox views model height precision (fun i => (D i).eval (C z)) d H

variable {views : (qbar →+* ℂ) → τ → Prop} {model : τ → (I → MvPolynomial V ℂ) → Prop}
  {h p : ℝ}

theorem ArithApprox.weaken {h' p' : ℝ} {D d H}
    (ha : ArithApprox views model h p D d H) (hh : h ≤ h') (hp : p' ≤ p) :
    ArithApprox views model h' p' D d H where
  ne := ha.ne
  integral_den := ha.integral_den
  house_den σ := (ha.house_den σ).trans (Real.exp_le_exp.mpr hh)
  integral := ha.integral
  house σ i := (ha.house σ i).trans (Real.exp_le_exp.mpr hh)
  high i := (ha.high i).trans (Real.exp_le_exp.mpr (neg_le_neg hp))
  low σ t hv := by
    obtain ⟨X, hm, he⟩ := ha.low σ t hv
    exact ⟨X, hm, fun i => (he i).trans (Real.exp_le_exp.mpr (neg_le_neg hp))⟩

theorem Deform.weaken {h' p' : ℝ} {T}
    (ha : Deform views model h p T) (hh : h ≤ h') (hp : p' ≤ p) :
    Deform views model h' p' T := by
  obtain ⟨D, h0, ha⟩ := ha
  refine ⟨D, h0, fun z hz => ?_⟩
  obtain ⟨d, H, hH⟩ := ha z hz
  exact ⟨_, _, hH.weaken hh hp⟩

section Affine

variable [Fintype I] {J : Type*} {model' : τ → (J → MvPolynomial V ℂ) → Prop} {g : ℝ}

private theorem error_affine (a : I → ℂ) (b : ℂ) (hb : ‖b‖ + ∑ i, ‖a i‖ ≤ Real.exp g)
    {X Y : I → MvPolynomial V ℂ} (hxy : ∀ i, ‖X i - Y i‖ ≤ Real.exp (-p)) :
    ‖(C b + ∑ i, C (a i) * X i) - (C b + ∑ i, C (a i) * Y i)‖ ≤ Real.exp (-(p - g)) := by
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg,
    Real.exp_add]
  have ha : ∑ i, ‖a i‖ ≤ Real.exp g := (le_add_of_nonneg_left (norm_nonneg b)).trans hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub]
  refine (norm_mul_le ..).trans ?_
  rw [norm_C]
  exact mul_le_mul_of_nonneg_left (hxy i) (norm_nonneg _)

private theorem house_affine (a : I → ℂ) (b : ℂ)
    (hb : ‖b‖ + ∑ i, ‖a i‖ ≤ Real.exp g) (hh : 0 ≤ h)
    {X : I → MvPolynomial V ℂ} (hx : ∀ i, ‖X i‖ ≤ Real.exp h) :
    ‖C b + ∑ i, C (a i) * X i‖ ≤ Real.exp (h + g) := by
  rw [add_comm h, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
  rw [add_mul, Finset.sum_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_C]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp hh)
  · refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_mul_le ..).trans ?_
    rw [norm_C]
    exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)

theorem ArithApprox.affine {D d H}
    (ha : ArithApprox views model h p D d H)
    (a : J → I → qbar) (b : J → qbar)
    (hh : 0 ≤ h) (hg : 0 ≤ g)
    (hai : ∀ j i, IsIntegral ℤ (a j i)) (hbi : ∀ j, IsIntegral ℤ (b j))
    (hsize : ∀ (σ : qbar →+* ℂ) j, ‖σ (b j)‖ + ∑ i, ‖σ (a j i)‖ ≤ Real.exp g)
    (hmodel : ∀ σ t, views σ t → ∀ X, model t X →
      model' t (fun j => C (σ (b j)) + ∑ i, C (σ (a j i)) * X i)) :
    ArithApprox views model' (h + g) (p - g)
      (fun j => C (algebraMap qbar ℂ (b j)) + ∑ i, C (algebraMap qbar ℂ (a j i)) * D i) d
      (fun j => C (b j) + ∑ i, C (a j i) * H i) where
  ne := ha.ne
  integral_den := ha.integral_den
  house_den σ := (ha.house_den σ).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hg))
  integral j c := by
    classical
    rw [coeff_add_apply, coeff_C_apply, coeff_sum_apply, mul_add, Finset.mul_sum]
    apply IsIntegral.add
    · split
      · exact ha.integral_den.mul (hbi j)
      · rw [mul_zero]; exact isIntegral_zero
    · refine IsIntegral.sum _ fun i _ => ?_
      rw [coeff_C_mul_apply, mul_left_comm]
      exact (hai j i).mul (ha.integral i c)
  house σ j := by
    simp only [map_add, map_sum, map_mul, map_C]
    exact house_affine _ _ (hsize σ j) hh (ha.house σ)
  high j := by
    simp only [map_add, map_sum, map_mul, map_C]
    exact error_affine _ _ (hsize _ j) ha.high
  low σ t hv := by
    obtain ⟨X, hm, he⟩ := ha.low σ t hv
    refine ⟨_, hmodel σ t hv X hm, fun j => ?_⟩
    simp only [map_add, map_sum, map_mul, map_C]
    exact error_affine _ _ (hsize σ j) he

/-- Transport deformation by a controlled integral affine map. -/
theorem Deform.affine {T} (ha : Deform views model h p T)
    (a : J → I → qbar) (b : J → qbar)
    (hh : 0 ≤ h) (hg : 0 ≤ g)
    (hai : ∀ j i, IsIntegral ℤ (a j i)) (hbi : ∀ j, IsIntegral ℤ (b j))
    (hsize : ∀ (σ : qbar →+* ℂ) j, ‖σ (b j)‖ + ∑ i, ‖σ (a j i)‖ ≤ Real.exp g)
    (hmodel : ∀ σ t, views σ t → ∀ X, model t X →
      model' t (fun j => C (σ (b j)) + ∑ i, C (σ (a j i)) * X i)) :
    Deform views model' (h + g) (p - g)
      (fun j => C (algebraMap qbar ℂ (b j)) + ∑ i, C (algebraMap qbar ℂ (a j i)) * T i) := by
  obtain ⟨D, h0, hD⟩ := ha
  refine ⟨fun j => Polynomial.C (C (algebraMap qbar ℂ (b j))) +
    ∑ i, Polynomial.C (C (algebraMap qbar ℂ (a j i))) * D i, ?_, ?_⟩
  · simp [Polynomial.eval_finsetSum, h0]
  · intro z hz
    obtain ⟨d, H, ha⟩ := hD z hz
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_mul]
    exact ⟨_, _, ha.affine a b hh hg hai hbi hsize hmodel⟩

end Affine

end OAI.NumberTheory.Transcendence.CurvePeriods.Boost
