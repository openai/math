module

public import OAI.NumberTheory.Langlands.HeckeChar.GlobalTail
public import OAI.NumberTheory.Langlands.HeckeChar.GlobalInputs
import OAI.NumberTheory.Langlands.ProductFormula

/-!
# Global Tate unfolding
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open _root_.MeasureTheory Filter
open scoped NNReal

variable {F : Type} [Field F] [NumberField F]
variable (χ : HeckeChar F)

@[expose] def periodize (f : Idele F → ℂ) (x : Idele F) : ℂ :=
  ∑' a : Fˣ, f (Idele.principal F a * x)

/-- What is needed of a concrete quotient-Haar normalization. -/
structure UnfoldLaw (μ ν : Measure (Idele F)) (c : ℝ≥0) : Prop where
  inv_invariant : μ.IsInvInvariant
  map_haar : (ν.map (IdeleClass.mk F)).IsHaarMeasure
  scale : (ν.map (IdeleClass.mk F)).map height = c • volume
  integral {f : Idele F → ℂ} (hm : Measurable f) (hi : Integrable f μ) :
    Integrable (periodize f) ν ∧ (∫ x, periodize f x ∂ν) = ∫ x, f x ∂μ

variable {f g : Adele F → ℂ}

theorem PoissonPair.symm (p : PoissonPair f g) : PoissonPair g f := by
  refine ⟨p.summable_right, p.summable_left, fun x ↦ ?_⟩
  rw [p.eqn, inv_inv, map_inv]
  simp

private theorem split_sum (x : Idele F)
    (h : Summable (fun a : F ↦ f (algebraMap F _ a * x))) :
    (∑' a : F, f (algebraMap F _ a * x)) = f 0 + periodize (fun y ↦ f y) x := by
  classical
  rw [h.tsum_eq_add_tsum_ite 0, ← Units.val_injective.tsum_eq]
  · simp [periodize]
  intro a ha
  have : a ≠ 0 := by rintro rfl; exact ha (ite_eq_left rfl)
  exact ⟨Units.mk0 _ this,rfl⟩

private def small (f : Adele F → ℂ) (s : ℂ) (x : Idele F) :=
  χ.integrand f s x - χ.large f s x

private theorem small_eq (s : ℂ) (x : Idele F) :
    χ.small f s x = f x * χ.polar s (IdeleClass.mk F x) := by
  rw [small, large, integrand, polar]
  rw [← sub_eq_iff_eq_add'.mpr (cut_add (height (IdeleClass.mk F x))).symm]
  ring

private theorem large_inv (s : ℂ) (x : Idele F) :
    χ⁻¹.large g (1-s) x⁻¹ =
      g (x⁻¹ : Idele F) * χ.polar (s-1) (IdeleClass.mk F x) := by
  rw [large, integrand, map_inv, height_inv, neg_neg, twistVal_inv, polar]; ring

private theorem periodize_large_inv (s : ℂ) (x : Idele F) :
    periodize (fun y ↦ χ⁻¹.large g (1-s) y⁻¹) x =
      periodize (fun y ↦ g y) x⁻¹ * χ.polar (s-1) (IdeleClass.mk F x) := by
  rw [periodize, ← (Equiv.inv Fˣ).tsum_eq]
  simp only [Equiv.inv_apply, large_inv]
  simp only [mul_inv, map_mul, IdeleClass.mk_principal,
    one_mul, tsum_mul_right]
  simp only [map_inv, inv_inv, periodize]

private theorem periodize_small (p : PoissonPair f g) (s : ℂ) (x : Idele F) :
    periodize (χ.small f s) x = periodize (fun y ↦ χ⁻¹.large g (1-s) y⁻¹) x -
      f 0 * χ.polar s (IdeleClass.mk F x) +
      g 0 * χ.polar (s-1) (IdeleClass.mk F x) := by
  have he : periodize (χ.small f s) x =
      periodize (fun y ↦ f y) x * χ.polar s (IdeleClass.mk F x) := by
    simp only [periodize, small_eq, map_mul, IdeleClass.mk_principal, one_mul, tsum_mul_right]
  have h := p.eqn x
  rw [split_sum _ (p.summable_left _), split_sum _ (p.summable_right _)] at h
  rw [he, periodize_large_inv, eq_sub_iff_add_eq'.mpr h]
  unfold polar
  rw [twistVal_sub_one, IdeleClass.modulus_mk, Complex.ofReal_inv]
  ring

variable {μ ν : Measure (Idele F)} {c : ℝ≥0}

private theorem polar_term (u : UnfoldLaw μ ν c) {s : ℂ} (hs : 0 < s.re + χ.exponent)
    (z : ℂ) :
    Integrable (fun x ↦ z * χ.polar s (IdeleClass.mk F x)) ν ∧
      (∫ x, z * χ.polar s (IdeleClass.mk F x) ∂ν) =
        z * χ.poleCoeff c / (s + χ.param) := by
  have := u.map_haar
  have hi := χ.integrable_polar (ν.map (IdeleClass.mk F)) hs
  have hm := (map_continuous (IdeleClass.mk F)).measurable
  refine ⟨(hi.comp_measurable hm).const_mul z, ?_⟩
  rw [integral_const_mul, ← integral_map hm.aemeasurable hi.aestronglyMeasurable,
    χ.integral_polar _ u.scale hs, mul_div_assoc]

/-- Continued expression. -/
@[expose] def zetaExpr (μ : Measure (Idele F)) (c : ℂ) (f g : Adele F → ℂ) (s : ℂ) :=
  χ.tail μ f s + χ⁻¹.tail μ g (1-s) -
    f 0 * χ.poleCoeff c / (s + χ.param) +
    g 0 * χ.poleCoeff c / (s + χ.param - 1)

theorem zetaExpr_eq (u : UnfoldLaw μ ν c) (p : PoissonPair f g)
    (hf : GoodTest μ f) (hg : GoodTest μ g) {s : ℂ} (hs : 1 < s.re + χ.exponent) :
    χ.zetaExpr μ c f g s = χ.zeta μ f s := by
  have := u.inv_invariant
  have h₁ := hf.integrable χ hs
  have h₂ := hf.integrable_large χ s
  obtain ⟨hd,ed⟩ := u.integral (f := fun x ↦ χ⁻¹.large g (1-s) x⁻¹)
    ((χ⁻¹.measurable_large hg.continuous (1-s)).comp measurable_inv)
    ((hg.integrable_large χ⁻¹ (1-s)).comp_inv)
  obtain ⟨hp,ep⟩ := χ.polar_term u (one_pos.trans hs) (f 0)
  obtain ⟨hq,eq⟩ := χ.polar_term u (s := s - 1)
    (by rw [Complex.sub_re, Complex.one_re]; linarith) (g 0)
  have e := (u.integral (f := χ.small f s)
    ((χ.continuous_integrand hf.continuous s).measurable.sub
      (χ.measurable_large hf.continuous s)) (h₁.sub h₂)).2
  rw [funext (periodize_small χ p s), integral_add (hd.sub' hp) hq, integral_sub hd hp,
    ed, ep, eq] at e
  unfold small at e
  rw [integral_inv_eq_self, integral_sub h₁ h₂,
    show s - 1 + χ.param = s + χ.param - 1 by ring] at e
  rw [zeta, ← eq_sub_iff_add_eq.mp e, zetaExpr, tail, tail]
  ring

theorem zetaExpr_symm (z : ℂ) (s : ℂ) :
    χ.zetaExpr μ z f g s = χ⁻¹.zetaExpr μ z g f (1-s) := by
  rw [zetaExpr, zetaExpr, inv_inv, sub_sub_cancel, poleCoeff_inv, param_inv,
    show 1 - s + -χ.param - 1 = -(s + χ.param) by ring,
    show 1 - s + -χ.param = -(s + χ.param - 1) by ring, div_neg, div_neg]
  ring

theorem zetaExpr_eq_dual (u : UnfoldLaw μ ν c) (p : PoissonPair f g)
    (hf : GoodTest μ f) (hg : GoodTest μ g) {s : ℂ} (hs : s.re + χ.exponent < 0) :
    χ.zetaExpr μ c f g s = χ⁻¹.zeta μ g (1-s) := by
  rw [zetaExpr_symm]
  exact χ⁻¹.zetaExpr_eq u p.symm hg hf
    (by rw [exponent_inv, Complex.sub_re, Complex.one_re]; linarith)

end OAI.NumberTheory.Langlands.HeckeChar
