module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Exponential moment bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open MeasureTheory ProbabilityTheory Real

/-- Integral upper bound, bundled with integrability. -/
structure Bill (μ : Measure ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop where
  int : Integrable f μ
  bound : ∫ x, f x ∂μ ≤ a

/-- Bound on moment-generating function at slope `t`. -/
def Moment (μ : Measure ℝ) (t c : ℝ) : Prop :=
  Bill μ (fun x => exp (t*x)) (exp c)

variable {μ ν : Measure ℝ} {a b : ℝ}

namespace Bill
variable {f g : ℝ → ℝ}

lemma weaken (h : Bill μ f a) (h' : a ≤ b) : Bill μ f b :=
  ⟨h.int, h.bound.trans h'⟩

lemma add (h : Bill μ f a) (k : Bill μ g b) : Bill μ (fun x => f x + g x) (a+b) :=
  ⟨h.int.add k.int, (integral_add h.int k.int).trans_le (add_le_add h.bound k.bound)⟩

lemma scale (h : Bill μ f a) (hb : 0 ≤ b) : Bill μ (fun x => b * f x) (b*a) :=
  ⟨h.int.const_mul _, (integral_const_mul ..).trans_le (mul_le_mul_of_nonneg_left h.bound hb)⟩

lemma scale_iff (hb : 0 < b) : Bill μ (fun x => b * f x) (b*a) ↔ Bill μ f a := by
  refine ⟨fun h => ?_, (·.scale hb.le)⟩
  simpa only [inv_mul_cancel_left₀ hb.ne'] using h.scale (inv_nonneg.mpr hb.le)

lemma mono (h : Bill μ f a) (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) (hle : ∀ x, g x ≤ f x) :
    Bill μ g a where
  int := h.int.mono' hg.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact hle x)
  bound := (integral_mono_of_nonneg (.of_forall h0) h.int (.of_forall hle)).trans h.bound

lemma sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {a : ι → ℝ} (h : ∀ i, Bill μ (f i) (a i)) :
    Bill μ (fun x => ∑ i, f i x) (∑ i, a i) where
  int := integrable_finsetSum _ (fun i _ => (h i).int)
  bound := (integral_finsetSum _ (fun i _ => (h i).int)).trans_le
    (Finset.sum_le_sum fun i _ => (h i).bound)

lemma swap [SFinite μ] [SFinite ν] (f : ℝ → ℝ → ℝ)
    (hc : Continuous (Function.uncurry f)) (hn : ∀ x y, 0 ≤ f x y)
    (hint : ∀ x, Integrable (f x) ν) (h : Bill μ (fun x => ∫ y, f x y ∂ν) a) :
    Bill ν (fun y => ∫ x, f x y ∂μ) a := by
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨.of_forall hint, ?_⟩
    simpa only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hn ..)] using h.int
  exact ⟨hi.integral_prod_right, (integral_integral_swap hi).symm.trans_le h.bound⟩

lemma swap_iff [SFinite μ] [SFinite ν] (f : ℝ → ℝ → ℝ)
    (hc : Continuous (Function.uncurry f)) (hn : ∀ x y, 0 ≤ f x y)
    (hint : ∀ x, Integrable (f x) ν) (hint' : ∀ y, Integrable (fun x => f x y) μ) :
    Bill μ (fun x => ∫ y, f x y ∂ν) a ↔ Bill ν (fun y => ∫ x, f x y ∂μ) a :=
  ⟨swap f hc hn hint, swap (fun y x => f x y) (hc.comp continuous_swap) (fun _ _ => hn ..) hint'⟩

end Bill

namespace Moment

lemma weaken {t} (h : Moment μ t a) (h' : a ≤ b) : Moment μ t b :=
  Bill.weaken h (exp_le_exp.mpr h')

lemma conv [SFinite μ] [SFinite ν] {t} (h : Moment μ t a) (k : Moment ν t b) :
    Moment (μ.conv ν) t (a+b) := by
  rw [Moment, Measure.conv, exp_add]
  constructor
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, mul_add, exp_add]
    exact h.int.mul_prod k.int
  · rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [mul_add, exp_add]
    rw [integral_prod_mul (fun x => exp (t*x)) (fun x => exp (t*x))]
    exact mul_le_mul h.bound k.bound (integral_nonneg fun _ => (exp_pos _).le) (exp_pos _).le

lemma gaussian (v : NNReal) (t : ℝ) : Moment (gaussianReal 0 v) t (v * t^2/2) := by
  refine ⟨integrable_exp_mul_gaussianReal t, le_of_eq ?_⟩
  rw [← show (0*t+v*t^2/2) = (v*t^2/2) by ring]
  exact congrFun mgf_fun_id_gaussianReal t

lemma spread {t s} (h : Moment μ (t*s) a) : Moment (μ.map (s * ·)) t a where
  int := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, ← mul_assoc]
    exact h.int
  bound := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [← mul_assoc]
    exact h.bound

end Moment
end OAI.NumberTheory.ShaFiniteness.Edge
