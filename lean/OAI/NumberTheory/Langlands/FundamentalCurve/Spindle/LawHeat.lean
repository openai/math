module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Convolution

/-!
# Heat of centered convolution
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open MeasureTheory
open scoped ENNReal

def temp (μ : Measure ℝ) (a : ℝ) :=
  ∫⁻ x, ENNReal.ofReal ((x-a)^2) ∂μ

structure AtCenter (μ : Measure ℝ) (a : ℝ) : Prop where
  first : Integrable (fun x => x - a) μ
  zero : ∫ x, x - a ∂μ = 0

variable {μ ν : Measure ℝ}

lemma same_heat (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (fn : ∀ x, 0 ≤ f x) (gn : ∀ x, 0 ≤ g x)
    (d : ℝ → ℝ) (h : ∀ x, f x = g x + d x) (hd : Integrable d μ) (z : ∫ x, d x ∂μ = 0) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  by_cases F : Integrable f μ
  · have G : Integrable g μ := by
      rw [show g = f-d from funext fun x => (eq_sub_iff_add_eq.mpr (h x).symm)]
      exact F.sub hd
    rw [← ofReal_integral_eq_lintegral_ofReal F (ae_of_all _ fn),
      ← ofReal_integral_eq_lintegral_ofReal G (ae_of_all _ gn),
      funext h,integral_add G hd,z,add_zero]
  have G : ¬ Integrable g μ := fun G => F (by rw [funext h]; exact G.add hd)
  rw [← lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all _ fn),
    not_ne_iff] at F
  rw [← lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable (ae_of_all _ gn),
    not_ne_iff] at G
  rw [F,G]

lemma temp_shift {a} (h : AtCenter μ a) (b : ℝ) :
    temp μ b = temp μ a + ENNReal.ofReal ((a-b)^2) * μ Set.univ := by
  have e := same_heat (μ := μ) (fun x => (x-b)^2) (fun x => (x-a)^2 + (a-b)^2)
    (by fun_prop) (by fun_prop) (fun _ => sq_nonneg _) (by intro; positivity)
    (fun x => (2*(a-b)) * (x-a)) (by intro; ring)
    (h.first.const_mul _) (by rw [integral_const_mul,h.zero,mul_zero])
  simp_rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at e
  rw [temp,e,lintegral_add_right _ measurable_const,lintegral_const,temp]

lemma temp_conv {a b} [SFinite ν] (h : AtCenter ν b) :
    temp (μ ∗ ν) (a+b) = temp μ a * ν Set.univ + temp ν b * μ Set.univ := by
  have e (x) :
      (∫⁻ y, ENNReal.ofReal ((x+y-(a+b))^2) ∂ν) =
        temp ν b + ENNReal.ofReal ((x-a)^2) * ν Set.univ := by
    simp_rw [show ∀ y, x+y-(a+b) = y-(b-(x-a)) by intro; ring]
    rw [← temp,temp_shift h]
    simp
  rw [temp,Measure.lintegral_conv (by fun_prop)]
  simp_rw [e]
  rw [lintegral_add_left measurable_const,lintegral_const,lintegral_mul_const _ (by fun_prop),
    add_comm]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
