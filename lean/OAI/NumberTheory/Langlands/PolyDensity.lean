module

public import OAI.NumberTheory.Langlands.UnitDefs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Polynomial growth densities

Weighting temperate measures by measures of polynomial growth. No smoothness required.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open Filter SchwartzMap
open scoped ENNReal

namespace OAI.NumberTheory.Langlands

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℝ}

/-- Weight by the **positive part**. -/
def weightMeasure (μ : Measure E) (f : E → ℝ) : Measure E :=
  μ.withDensity (fun x => ENNReal.ofReal (f x))

lemma weightMeasure_absolutelyContinuous (μ : Measure E) (f : E → ℝ) :
    weightMeasure μ f ≪ μ :=
  withDensity_absolutelyContinuous _ _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma integrable_weightMeasure' (hf : Measurable f) {φ : E → F} :
    Integrable φ (weightMeasure μ f) ↔ Integrable (fun x => (f x)⁺ • φ x) μ :=
  integrable_withDensity_iff_integrable_smul hf.real_toNNReal

lemma integral_weightMeasure' (hf : Measurable f) (φ : E → F) :
    ∫ x, φ x ∂(weightMeasure μ f) = ∫ x, (f x)⁺ • φ x ∂μ :=
  integral_withDensity_eq_integral_smul hf.real_toNNReal φ

lemma integrable_weightMeasure (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) {φ : E → F} :
    Integrable φ (weightMeasure μ f) ↔ Integrable (fun x => f x • φ x) μ := by
  simp_rw [integrable_weightMeasure' hf, posPart_eq_self.mpr (hn _)]

lemma integral_weightMeasure (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (φ : E → F) :
    ∫ x, φ x ∂(weightMeasure μ f) = ∫ x, f x • φ x ∂μ := by
  simp_rw [integral_weightMeasure' hf, posPart_eq_self.mpr (hn _)]

variable [NormedAddCommGroup E]

/-- Measurable density of at most polynomial growth. -/
structure IsPolyDensity (f : E → ℝ) : Prop where
  measurable : Measurable f
  bound : ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, |f x| ≤ C * (1 + ‖x‖)^n

namespace IsPolyDensity

lemma of_bound (hf : Measurable f) (n : ℕ) (C : ℝ)
    (h : ∀ x, |f x| ≤ C * (1 + ‖x‖)^n) : IsPolyDensity f :=
  ⟨hf, n, |C|, abs_nonneg _, fun x =>
    (h x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩

lemma const (c : ℝ) : IsPolyDensity (fun _ : E => c) :=
  of_bound measurable_const 0 |c| (by simp)

lemma of_bounded (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) : IsPolyDensity f :=
  of_bound hf 0 C (by simpa using h)

lemma of_le (hf : Measurable f) (hg : IsPolyDensity g)
    (h : ∀ x, |f x| ≤ |g x|) : IsPolyDensity f := by
  obtain ⟨n, C, hC, b⟩ := hg.bound
  exact ⟨hf, n, C, hC, fun x => (h x).trans (b x)⟩

lemma neg (hf : IsPolyDensity f) : IsPolyDensity (fun x => -f x) :=
  of_le hf.measurable.neg hf fun _ => (abs_neg _).le

lemma abs (hf : IsPolyDensity f) : IsPolyDensity (fun x => |f x|) :=
  of_le hf.measurable.norm hf fun _ => (abs_abs _).le

lemma posPart (hf : IsPolyDensity f) : IsPolyDensity (fun x => (f x)⁺) := by
  refine of_le (hf.measurable.max measurable_const) hf fun x => ?_
  rw [abs_of_nonneg (posPart_nonneg (f x))]
  exact max_le (le_abs_self _) (abs_nonneg _)

lemma add (hf : IsPolyDensity f) (hg : IsPolyDensity g) :
    IsPolyDensity (fun x => f x + g x) := by
  obtain ⟨m, C, hC, b⟩ := hf.bound
  obtain ⟨n, D, hD, c⟩ := hg.bound
  refine of_bound (hf.measurable.add hg.measurable) (max m n) (C + D) fun x => ?_
  refine (abs_add_le _ _).trans ((add_le_add (b x) (c x)).trans ?_)
  rw [add_mul]
  have : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  gcongr <;> simp

lemma sub (hf : IsPolyDensity f) (hg : IsPolyDensity g) :
    IsPolyDensity (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : IsPolyDensity f) (hg : IsPolyDensity g) :
    IsPolyDensity (fun x => f x * g x) := by
  obtain ⟨m, C, hC, b⟩ := hf.bound
  obtain ⟨n, D, hD, c⟩ := hg.bound
  refine of_bound (hf.measurable.mul hg.measurable) (m + n) (C * D) fun x => ?_
  rw [abs_mul, pow_add, mul_mul_mul_comm C]
  exact mul_le_mul (b x) (c x) (abs_nonneg _) (by positivity)

lemma pow (hf : IsPolyDensity f) (n : ℕ) : IsPolyDensity (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simpa only [pow_succ] using ih.mul hf

variable [BorelSpace E]

lemma norm : IsPolyDensity (fun x : E => ‖x‖) :=
  of_bound measurable_norm 1 1 (by simp)

lemma id : IsPolyDensity (fun x : ℝ => x) :=
  of_le measurable_id norm (by simp)

omit [BorelSpace E] in
lemma of_log (hf : Measurable f)
    (h : ∃ C : ℝ, ∀ x, |f x| ≤ C * Real.log (2 + ‖x‖)) : IsPolyDensity f := by
  obtain ⟨C, h⟩ := h
  refine of_bound hf 1 |C| fun x => (h x).trans ?_
  rw [pow_one]
  refine mul_le_mul (le_abs_self _) ?_ (Real.log_nonneg ?_) (abs_nonneg _)
  · linarith [Real.log_le_sub_one_of_pos (show 0 < 2 + ‖x‖ by positivity)]
  · linarith [norm_nonneg x]

/-- Polynomial densities preserve temperate growth. -/
lemma temperate (hf : IsPolyDensity f) (μ : Measure E) [μ.HasTemperateGrowth] :
    (weightMeasure μ f).HasTemperateGrowth := by
  obtain ⟨n, C, hC, b⟩ := hf.posPart.bound
  obtain ⟨m, hm⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := μ)
  refine ⟨m + n, (integrable_weightMeasure' hf.measurable).2 ?_⟩
  refine (hm.const_mul C).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (hf.posPart.measurable.mul (by fun_prop)).aestronglyMeasurable
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (b x) (by positivity)).trans ?_
  rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by positivity), Nat.cast_add,
    show (n : ℝ) + -(m + n) = -m by ring]

variable [NormedSpace ℝ E] [SecondCountableTopology E]

lemma integrable (hf : IsPolyDensity f) [μ.HasTemperateGrowth] (φ : 𝓢(E, F)) :
    Integrable (fun x => f x • φ x) μ := by
  have := hf.temperate μ
  have := hf.neg.temperate μ
  have ip := (integrable_weightMeasure' hf.measurable).1
    (φ.integrable (μ := weightMeasure μ f))
  have ineg := (integrable_weightMeasure' hf.neg.measurable).1
    (φ.integrable (μ := weightMeasure μ (fun x => -f x)))
  simpa only [← sub_smul, posPart_neg, posPart_sub_negPart] using ip.sub' ineg

lemma integrable_mul (hf : IsPolyDensity f) [μ.HasTemperateGrowth] (φ : 𝓢(E, ℂ)) :
    Integrable (fun x => φ x * f x) μ := by
  simpa [Complex.real_smul, mul_comm] using hf.integrable (μ := μ) φ

lemma integral (hf : IsPolyDensity f) [μ.HasTemperateGrowth] (φ : 𝓢(E, F)) :
    ∫ x, f x • φ x ∂μ =
      (∫ x, φ x ∂(weightMeasure μ f)) - ∫ x, φ x ∂(weightMeasure μ (fun x => -f x)) := by
  rw [integral_weightMeasure' hf.measurable, integral_weightMeasure' hf.neg.measurable,
    ← integral_sub (hf.posPart.integrable φ) (hf.neg.posPart.integrable φ)]
  simp only [← sub_smul, posPart_neg, posPart_sub_negPart]

lemma continuous_integral (hf : IsPolyDensity f) (μ : Measure E) [μ.HasTemperateGrowth] :
    Continuous (fun φ : 𝓢(E, F) => ∫ x, f x • φ x ∂μ) := by
  have := hf.temperate μ
  have := hf.neg.temperate μ
  simp_rw [hf.integral]
  exact (integralCLM ℝ (weightMeasure μ f)).continuous.sub
    (integralCLM ℝ (weightMeasure μ (fun x => -f x))).continuous

end IsPolyDensity

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.MeasureTheory.Measure
open _root_.MeasureTheory.Measure
open Langlands

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

lemma HasTemperateGrowth.mono {μ ν : Measure E} (h : μ ≤ ν)
    (hν : ν.HasTemperateGrowth) : μ.HasTemperateGrowth := by
  obtain ⟨⟨n, hn⟩⟩ := hν
  exact ⟨n, hn.mono_measure h⟩

instance (μ : Measure E) [h : μ.HasTemperateGrowth] (s : Set E) :
    (μ.restrict s).HasTemperateGrowth :=
  h.mono restrict_le_self

variable [BorelSpace E]

instance (μ ν : Measure E) [h : μ.HasTemperateGrowth] [k : ν.HasTemperateGrowth] :
    (μ + ν).HasTemperateGrowth := by
  let f (n : ℕ) (x : E) := (1 + ‖x‖) ^ (-(n : ℝ))
  have mono {a b : ℕ} {m : Measure E} (hab : a ≤ b) (ha : Integrable (f a) m) :
      Integrable (f b) m := by
    refine ha.mono' (Measurable.aestronglyMeasurable (by unfold f; fun_prop))
       (Eventually.of_forall fun x => ?_)
    unfold f
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow_of_exponent_le (by simp) (by gcongr)
  obtain ⟨⟨a, ha⟩⟩ := h
  obtain ⟨⟨b, hb⟩⟩ := k
  exact ⟨max a b, (mono (le_max_left a b) ha).add_measure (mono (le_max_right a b) hb)⟩

end OAI.NumberTheory.Langlands.MeasureTheory.Measure

namespace OAI.NumberTheory.Langlands

open Set

variable {μ : Measure ℝ} {u w f : ℝ → ℝ}

lemma HasUnitBound.weight (h : HasUnitBound μ u) (hw : ∀ t, 0 ≤ w t)
    (C : ℝ) (hf : ∀ t x, |x - t| ≤ 1 → f x ≤ C * w t) :
    HasUnitBound (weightMeasure μ f) (fun t => w t * u t) := by
  obtain ⟨D, hD, b⟩ := h
  refine ⟨|C| * D, by positivity, fun t => ?_⟩
  rw [weightMeasure, withDensity_apply _ measurableSet_Icc, mul_mul_mul_comm |C|,
    ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (hw t))]
  refine le_trans ?_ (mul_le_mul_right (b t) _)
  rw [← setLIntegral_const]
  apply setLIntegral_mono measurable_const
  rintro x ⟨hx, hx'⟩
  apply ENNReal.ofReal_le_ofReal
  exact (hf t x (abs_le.mpr ⟨by linarith, by linarith⟩)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (hw t))


lemma hasUnitBound_volume_one : HasUnitBound (volume : Measure ℝ) (fun _ => 1) := by
  refine ⟨2, by norm_num, fun t => ?_⟩
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma hasUnitBound_weight_volume (hw : ∀ t, 0 ≤ w t)
    (C : ℝ) (hf : ∀ t x, |x - t| ≤ 1 → f x ≤ C * w t) :
    HasUnitBound (weightMeasure volume f) w := by
  simpa only [mul_one] using hasUnitBound_volume_one.weight hw C hf

lemma HasUnitBound.weight_poly (h : HasUnitBound μ (fun _ => 1))
    (n : ℕ) (C : ℝ) (hf : ∀ x, f x ≤ C * (1 + |x|)^n) :
    HasUnitBound (weightMeasure μ f) (fun t => (1 + |t|)^n) := by
  have b t x (hx : |x - t| ≤ 1) : f x ≤ |C| * 2^n * (1 + |t|)^n := by
    rw [mul_assoc, ← mul_pow]
    apply (hf x).trans
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ n)
      (by positivity) (abs_nonneg _)
    linarith [abs_sub_abs_le_abs_sub x t, abs_nonneg t]
  simpa only [mul_one] using h.weight (w := fun t => (1 + |t|)^n) (fun _ => by positivity)
    _ b

lemma hasUnitBound_weight_log (C : ℝ) (hf : ∀ x, f x ≤ C * Real.log (2 + |x|)) :
    HasUnitBound (weightMeasure volume f) (fun t => Real.log (2 + |t|)) := by
  have nn t : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  refine hasUnitBound_weight_volume nn (|C| * 2) fun t x hx => ?_
  rw [mul_assoc]
  refine (hf x).trans (mul_le_mul (le_abs_self C) ?_ (nn x) (abs_nonneg _))
  have b : 2 + |x| ≤ (2 + |t|)^2 := by
    nlinarith [abs_sub_abs_le_abs_sub x t, abs_nonneg t]
  simpa [Real.log_pow] using Real.log_le_log (by positivity) b

end OAI.NumberTheory.Langlands
