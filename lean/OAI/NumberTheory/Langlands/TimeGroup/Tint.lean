module

public import OAI.NumberTheory.Langlands.TimeGroup.ArchLemmas
public import OAI.NumberTheory.Langlands.ExplicitArchDefs

/-!
# Inversion-evenization of a lambda test for Artin comparison

Start with a nonnegative test on the time group for intensity. To apply
Artin explicit formula, tint it by the exponential and inversion-evenize.
Then the archDist sum/difference become integrals against the two arch
bands. Here we do the real-variable algebra; the comparison will be done
on smooth tests supported off identity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.TimeGroup

open Multiplicative _root_.MeasureTheory Set Filter
open scoped ENNReal

variable {G : Type} [Group G]
    (f : TimeGroup G → ℝ) (g : G)

def tint (x : ℝ) : ℝ :=
  (Real.exp (x/2) * f (ofAdd x,g) + Real.exp (-x/2) * f (ofAdd (-x),g⁻¹)) / 2

theorem tint_nonneg (hf : 0 ≤ f) (x) : 0 ≤ tint f g x :=
  div_nonneg (add_nonneg (mul_nonneg (Real.exp_pos _).le (hf _))
    (mul_nonneg (Real.exp_pos _).le (hf _))) (by norm_num)

theorem tint_mul (x) :
    Real.exp (-x/2) * tint f g x =
      (f (ofAdd x,g) + Real.exp (-x) * f (ofAdd (-x),g⁻¹)) / 2 := by
  rw [tint, ← mul_div_assoc, mul_add, ← mul_assoc, ← Real.exp_add,
      show -x/2+x/2 = 0 by ring, Real.exp_zero, one_mul,
      ← mul_assoc, ← Real.exp_add, show -x/2+-x/2 = -x by ring]

def tintC (x : ℝ) : ℂ := tint f g x

theorem tintC_herm (x) : tintC f g⁻¹ (-x) = starRingEnd ℂ (tintC f g x) := by
  rw [tintC,tint,tintC,tint,neg_neg,inv_inv,Complex.conj_ofReal,add_comm]

theorem tintC_one (hf : f 1 = 0) : tintC f 1 0 = 0 := by
  rw [tintC,tint,neg_zero,inv_one,show ((ofAdd (0:ℝ),1) : TimeGroup G) = 1 from rfl,hf]
  simp

def TintRegular : Prop :=
  ∀ g, IntegrableOn (archIntegrand 0 (tintC f g)) (Ioi 0) ∧
    IntegrableOn (archIntegrand 1 (tintC f g)) (Ioi 0)

private def core (a x : ℝ) : ℝ :=
  (Real.exp (-x/2) * Real.exp (-a*x) * tint f g x - Real.exp (-x) * tint f g 0) /
    (1 - Real.exp (-x)^2)

private theorem core_eq (a x : ℝ) :
    (core f g a x : ℂ) = archIntegrand a (tintC f g) x := by
  rw [core,archIntegrand,tintC,tintC]
  push_cast
  rw [← Complex.exp_add,show -(x:ℂ)/2 + -a*x = -(1/2+(a:ℂ))*x by ring,
      pow_two, ← Complex.exp_add,show -(x:ℂ) + -x = -2*x by ring]

private theorem combine {x s d : ℝ} (hx : 0 < x)
    (hd : 2*d * (1-Real.exp (-x)^2) = 1+s*Real.exp (-x))
    (cancel : tintC f g 0 = 0 ∨ s = -1)
    (inv : g⁻¹ = g) :
    (archIntegrand 0 (tintC f g) x + (s:ℂ)*archIntegrand 1 (tintC f g) x).re =
      d * f (ofAdd x,g) + (Real.exp (-x)*d)*f (ofAdd (-x),g) := by
  have cp : 0 < 1 - Real.exp (-x)^2 := sub_pos.mpr
    (pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) (by norm_num))
  have h₀ := core_eq f g 0 x
  have h₁ := core_eq f g 1 x
  rw [Complex.ofReal_zero] at h₀
  rw [Complex.ofReal_one] at h₁
  have c : (1+s) * tint f g 0 = 0 := by
    rcases cancel with h|h
    · rw [tintC, Complex.ofReal_eq_zero] at h
      rw [h,mul_zero]
    rw [h]; ring
  rw [← h₀, ← h₁, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.ofReal_re, core,core,neg_zero,zero_mul,Real.exp_zero,mul_one,
    neg_one_mul, ← mul_div_assoc, ← add_div, div_eq_iff cp.ne']
  calc
    _ = (1 + s*Real.exp (-x))*(Real.exp (-x/2)*tint f g x) := by
      linear_combination -Real.exp (-x) * c
    _ = _ := by rw [← hd, tint_mul,inv]; ring
/-- Real fee matches an extended-nonnegative one. -/
def Credits (x : ℝ) (y : ℝ≥0∞) : Prop := 0 ≤ x ∧ ENNReal.ofReal x = y

namespace Credits
theorem add {x y X Y} (h : Credits x X) (g : Credits y Y) : Credits (x+y) (X+Y) :=
  ⟨add_nonneg h.1 g.1, by rw [ENNReal.ofReal_add h.1 g.1,h.2,g.2]⟩
theorem scale {x X a} (h : Credits x X) (ha : 0 ≤ a) :
    Credits (a*x) (ENNReal.ofReal a * X) :=
  ⟨mul_nonneg ha h.1, by rw [ENNReal.ofReal_mul ha,h.2]⟩
end Credits

private theorem halves {b : ℝ → ℝ≥0∞} (m : Measurable b) :
    ∫⁻ x, b x = ∫⁻ x in Ioi 0, (b x + b (-x)) := by
  have e := setLIntegral_map (μ := volume) (measurableSet_Iio (a := 0)) m measurable_neg
  rw [volume.measurePreserving_neg.map_eq, show Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 by ext; simp,
    Measure.restrict_congr_set Iio_ae_eq_Iic] at e
  rw [lintegral_add_left m, ← e, ← compl_Ioi, ← lintegral_union measurableSet_Ioi.compl disjoint_compl_right,
    union_compl_self, Measure.restrict_univ]

variable [MeasurableSpace G]

private theorem band (hf : 0 ≤ f) (m : Measurable f) (reg : TintRegular f)
    (inv : g⁻¹ = g) {s : ℝ} (cancel : tintC f g 0 = 0 ∨ s = -1)
    (d : ℝ → ℝ) (hn : ∀ x, 0 ≤ d x) (dm : Measurable d)
    (hd : ∀ x, 0 < x → 2*d x * (1-Real.exp (-x)^2) = 1+s*Real.exp (-x))
    (sym : ∀ x, d (-x) = Real.exp (-x) * d x) :
    Credits (archDist 0 (tintC f g) + (s:ℂ)*archDist 1 (tintC f g)).re
      (∫⁻ x, ENNReal.ofReal (f (ofAdd x,g)) ∂volume.withDensity (fun x => ENNReal.ofReal (d x))) := by
  let u := archIntegrand 0 (tintC f g)
  let v := archIntegrand 1 (tintC f g)
  let j := fun x => u x + (s:ℂ)*v x
  have h₀ : Integrable u (volume.restrict (Ioi 0)) := (reg g).1
  have h₁ : Integrable v (volume.restrict (Ioi 0)) := (reg g).2
  have hj := h₀.add (h₁.const_mul (s:ℂ))
  let b := fun x => d x * f (ofAdd x,g)
  have bm : Measurable (fun x => f (ofAdd x,g)) := m.comp (by fun_prop)
  have bp (x) : 0 ≤ b x := mul_nonneg (hn _) (hf _)
  have je (x) (hx : 0 < x) : (j x).re = b x + b (-x) := by
    unfold b
    rw [sym]
    exact combine f g hx (hd x hx) cancel inv
  have jp : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun x => (j x).re := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [je x hx]
    exact add_nonneg (bp _) (bp _)
  have eq : archDist 0 (tintC f g) + (s:ℂ)*archDist 1 (tintC f g) = ∫ x in Ioi 0, j x := by
    unfold j
    rw [integral_add h₀ (h₁.const_mul _),integral_const_mul]
    unfold u v archDist
    rcases cancel with h|h
    · rw [h]; ring
    · rw [h,Complex.ofReal_neg,Complex.ofReal_one]; ring
  have hi : Integrable j (volume.restrict (Ioi 0)) := hj
  have re : (∫ x in Ioi 0, j x).re = ∫ x in Ioi 0, (j x).re := (integral_re hi).symm
  have hir : Integrable (fun x => (j x).re) (volume.restrict (Ioi 0)) := hi.re
  rw [eq,re]
  refine ⟨integral_nonneg_of_ae jp, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hir jp,
    lintegral_withDensity_eq_lintegral_mul _ dm.ennreal_ofReal bm.ennreal_ofReal,
    halves (dm.ennreal_ofReal.mul bm.ennreal_ofReal)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [je x hx, ENNReal.ofReal_add (bp _) (bp _)]
  simp only [Pi.mul_apply,b,ENNReal.ofReal_mul (hn _)]

def archPay : ℝ :=
  (archDist 0 (tintC f 1) + archDist 1 (tintC f 1)).re +
    (archDist 0 (tintC f g) - archDist 1 (tintC f g)).re

theorem archPay_credits (hf : 0 ≤ f) (m : Measurable f) (reg : TintRegular f)
    (h : f 1 = 0) (inv : g⁻¹ = g) :
    Credits (archPay f g) (∫⁻ z, ENNReal.ofReal (f z) ∂archLambda g) := by
  rw [archLambda,lintegral_add_measure,lintegral_map m.ennreal_ofReal (by fun_prop),
    lintegral_map m.ennreal_ofReal (by fun_prop)]
  apply Credits.add
  · simpa only [Complex.ofReal_one,one_mul] using!
      band f 1 hf m reg inv_one (s := 1) (Or.inl (tintC_one f h)) plusDensity
        plusDensity_nonneg measurable_plusDensity (by
          intro x hx
          have p : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
          rw [plusDensity,abs_of_pos p]
          field_simp
          ring) plusDensity_neg
  · simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,← sub_eq_add_neg] using!
      band f g hf m reg inv (Or.inr rfl) minusDensity (fun _ => (minusDensity_pos _).le)
        continuous_minusDensity.measurable (by
          intro x _
          rw [minusDensity]
          field_simp
          ring) minusDensity_neg

end OAI.NumberTheory.Langlands.TimeGroup
