module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CostBound
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrated error envelope

Pairing positive and negative strikes makes the linear part cancel (or
give a favorable sign). For the error term one can compare near each end
to its own scalar baseline. The resulting envelope tail integral is
bounded by a first moment.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open _root_.MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {κ z t : ℝ}

lemma sel_mem (κ z t : ℝ) : sel κ z t ∈ Set.Icc 0 1 :=
  ⟨le_min (le_max_right ..) zero_le_one, min_le_right ..⟩

lemma sel_antitone (hκ : 0 ≤ κ) (t : ℝ) : Antitone (fun z => sel κ z t) := by
  intro z z' h
  exact min_le_min (max_le_max
    (div_le_div_of_nonneg_right (sub_le_sub le_rfl h) hκ) le_rfl) le_rfl

lemma sel_monotone (hκ : 0 ≤ κ) (z : ℝ) : Monotone (sel κ z) := by
  intro t t' h
  exact min_le_min (max_le_max
    (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) hκ) le_rfl) le_rfl

lemma sel_zero (hκ : 0 ≤ κ) (h : t ≤ z) : sel κ z t = 0 := by
  rw [sel, max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hκ),
    min_eq_left zero_le_one]

lemma sel_reflect (hκ : 0 < κ) (z t : ℝ) :
    1 - sel κ (-z) (-t) = sel κ (z - κ) t := by
  have e : (t - (z - κ)) / κ = 1 - (-t - -z) / κ := by
    field_simp
    ring
  rw [sel, sel, e]
  generalize (-t - -z) / κ = a
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, min_eq_left zero_le_one, max_eq_left (by linarith),
      min_eq_right (by linarith), sub_zero]
  rw [max_eq_left h]
  rcases le_total a 1 with h' | h'
  · rw [min_eq_left h', max_eq_left (by linarith), min_eq_left (by linarith)]
  · rw [min_eq_right h', sub_self, max_eq_right (by linarith), min_eq_left zero_le_one]

lemma sel_continuous (κ z : ℝ) : Continuous (sel κ z) := by
  unfold sel
  fun_prop

def envelope (κ z : ℝ) : ℝ := ∫ t, sel κ z t ∂gaussianReal 0 1

lemma integrable_sel (κ z : ℝ) : Integrable (sel κ z) (gaussianReal 0 1) := by
  refine (integrable_const (1 : ℝ)).mono' (sel_continuous κ z).aestronglyMeasurable ?_
  exact .of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sel_mem ..).1]
    exact (sel_mem ..).2

lemma envelope_mem (κ z : ℝ) : envelope κ z ∈ Set.Icc 0 1 := by
  refine ⟨integral_nonneg fun _ => (sel_mem ..).1, ?_⟩
  simpa [envelope] using integral_mono (integrable_sel κ z) (integrable_const (1 : ℝ))
    (fun _ => (sel_mem ..).2)

lemma envelope_antitone (hκ : 0 ≤ κ) : Antitone (envelope κ) :=
  fun _ _ hz => integral_mono (integrable_sel ..) (integrable_sel ..)
    fun t => sel_antitone hκ t hz

lemma envelope_reflect (hκ : 0 < κ) (z : ℝ) :
    1 - envelope κ (-z) = envelope κ (z - κ) := by
  let μ := gaussianReal 0 1
  have he : μ.map (fun t => -t) = μ := by simp [μ, gaussianReal_map_neg]
  calc
    _ = ∫ t, 1 - sel κ (-z) t ∂μ := by
      rw [integral_sub (integrable_const _) (integrable_sel ..)]
      simp [envelope]
    _ = ∫ t, 1 - sel κ (-z) (-t) ∂μ := by
      conv_lhs => rw [← he]
      exact integral_map continuous_neg.measurable.aemeasurable
        (continuous_const.sub (sel_continuous κ (-z))).aestronglyMeasurable
    _ = _ := by simp_rw [sel_reflect hκ]; rfl

lemma envelope_pair (hκ : 0 < κ) (z : ℝ) :
    envelope κ z + envelope κ (-z) ≤ 1 := by
  rw [← le_sub_iff_add_le, envelope_reflect hκ]
  exact envelope_antitone hκ.le (sub_le_self _ hκ.le)

private lemma slice (hκ : 0 ≤ κ) (t : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ z in (0 : ℝ)..T, sel κ (z - κ) t) ≤ κ + (1 + t^2) / 2 := by
  let s := κ + (1 + t^2) / 2
  have hs : 0 ≤ s := by unfold s; positivity
  have hf : Antitone (fun z => sel κ (z - κ) t) :=
    fun _ _ h => sel_antitone hκ t (by gcongr)
  have small {x : ℝ} (hx : 0 ≤ x) : (∫ z in (0 : ℝ)..x, sel κ (z - κ) t) ≤ x := by
    simpa using intervalIntegral.integral_mono_on (μ := volume) hx hf.intervalIntegrable
      (g := fun _ => 1) intervalIntegrable_const (fun _ _ => (sel_mem ..).2)
  rcases le_total T s with h | h
  · exact (small hT).trans h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := s) hf.intervalIntegrable hf.intervalIntegrable]
  refine le_trans (add_le_add (small hs) ?_) (add_zero s).le
  have hi := intervalIntegral.integral_mono_on (μ := volume) h hf.intervalIntegrable
    (g := fun _ => 0) intervalIntegrable_const (fun z hz => by
      exact (sel_zero hκ (by have := hz.1; unfold s at *; nlinarith only [this, sq_nonneg (t-1)])).le)
  simpa using hi

lemma envelope_integral (hκ : 0 ≤ κ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ z in (0 : ℝ)..T, envelope κ (z - κ)) ≤ 1 + κ := by
  rw [intervalIntegral.integral_of_le hT]
  have sq : (∫ t : ℝ, t^2 ∂gaussianReal 0 1) = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simpa [integral_id_gaussianReal] using hv
  have isq : Integrable (fun t : ℝ => t^2) (gaussianReal 0 1) :=
    MemLp.integrable_sq (f := id) (by simpa using memLp_id_gaussianReal 2)
  have ig : Integrable (fun t : ℝ => (1 + t^2) / 2) (gaussianReal 0 1) :=
    ((integrable_const _).add isq).div_const 2
  have hprod : Integrable (Function.uncurry fun z t => sel κ (z - κ) t)
      ((volume.restrict (Set.Ioc 0 T)).prod (gaussianReal 0 1)) := by
    have hc : Continuous (Function.uncurry fun z t => sel κ (z - κ) t) := by
      unfold Function.uncurry sel; fun_prop
    refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (sel_mem ..).1]
    exact (sel_mem ..).2
  unfold envelope
  rw [integral_integral_swap hprod]
  apply le_trans (b := ∫ t : ℝ, κ + (1 + t^2) / 2 ∂gaussianReal 0 1)
  · apply integral_mono hprod.integral_prod_right ((integrable_const _).add ig)
    intro t
    have hs := slice hκ t hT
    rw [intervalIntegral.integral_of_le hT] at hs
    exact hs
  rw [integral_add (integrable_const _) ig, integral_div, integral_add (integrable_const _) isq, sq]
  simp; linarith

private lemma symmetric_bound {H D T : ℝ} (hκ : 0 < κ)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hT : 0 ≤ T) (r : ℝ → ℝ)
    (ir : ∀ x y, IntervalIntegrable r volume x y)
    (hr₀ : ∀ z, r z ≤ H * envelope κ z + D * envelope κ z)
    (hr₁ : ∀ z, r z ≤ H * envelope κ z + D * (1 - envelope κ z)) :
    (∫ z in (-T)..T, r z) ≤ T * H + 2 * D * (1 + κ) := by
  have im : IntervalIntegrable (fun z => r (-z)) volume 0 T := by
    simpa using (ir 0 (-T)).comp_mul_left (c := -1)
  have ha : Antitone (fun z => envelope κ (z - κ)) :=
    fun _ _ h => envelope_antitone hκ.le (by gcongr)
  have id : IntervalIntegrable (fun z => 2 * D * envelope κ (z - κ)) volume 0 T :=
    ha.intervalIntegrable.const_mul _
  calc
    _ = (∫ z in (0 : ℝ)..T, r (-z) + r z) := by
      rw [intervalIntegral.integral_add im (ir ..), intervalIntegral.integral_comp_neg,
        neg_zero, intervalIntegral.integral_add_adjacent_intervals (ir ..) (ir ..)]
    _ ≤ ∫ z in (0 : ℝ)..T, H + 2 * D * envelope κ (z - κ) := by
      refine intervalIntegral.integral_mono_on hT (im.add (ir ..))
        (intervalIntegrable_const.add id) (fun z _ => ?_)
      have hz := hr₁ (-z)
      rw [envelope_reflect hκ] at hz
      have he : envelope κ z ≤ envelope κ (z - κ) :=
        envelope_antitone hκ.le (sub_le_self _ hκ.le)
      linarith only [hr₀ z, hz, mul_le_mul_of_nonneg_left (envelope_pair hκ z) hH,
        mul_le_mul_of_nonneg_left he hD]
    _ ≤ _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const id,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (envelope_integral hκ.le hT) (by positivity))

/-- Pointwise isolation (with any integrable extra charge `j`) implies
a winding bound on every symmetric interval. The error coefficient
here is the one multiplying `E|sel - s|`, e.g., twice a scalar budget
error. -/
lemma IntegralBound.of_isolation (hκ : 0 < κ)
    {H : ℝ≥0∞} (hH : H ≠ ⊤) {h : ℝ → ℝ≥0∞} (fin : ∀ z, h z ≠ ⊤)
    (meas : Measurable h)
    {j : ℝ → ℝ} (ij : ∀ x y, IntervalIntegrable j volume x y)
    {C : ℝ} (hj : ∀ T : ℝ, 0 ≤ T → (∫ z in (-T)..T, j z) ≤ C)
    {D : ℝ} (hD : 0 ≤ D)
    (iso : ∀ z s, s = 0 ∨ s = 1 → (h z).toReal ≤
      H.toReal * envelope κ z + D * (∫ t, |sel κ z t - s| ∂gaussianReal 0 1) + j z) :
    IntegralBound (2 * D * (1 + κ) + C) H h := by
  have hr₀ (z) : (h z).toReal - j z ≤ H.toReal * envelope κ z + D * envelope κ z := by
    rw [sub_le_iff_le_add]
    simpa only [sub_zero, abs_of_nonneg (sel_mem _ _ _).1, envelope] using iso z 0 (.inl rfl)
  have ihr (x y) : IntervalIntegrable (fun z => (h z).toReal) volume x y := by
    have ie : IntervalIntegrable (envelope κ) volume x y :=
      (envelope_antitone hκ.le).intervalIntegrable
    apply (((ie.const_mul H.toReal).add (ie.const_mul D)).add (ij ..)).mono_fun'
      meas.ennreal_toReal.aestronglyMeasurable
    refine .of_forall fun z => ?_
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact sub_le_iff_le_add.mp (hr₀ z)
  refine ⟨hH, fin, ihr, fun T hT => ?_⟩
  have hr₁ (z) : (h z).toReal - j z ≤ H.toReal * envelope κ z + D * (1 - envelope κ z) := by
    have ha (t) : |sel κ z t - 1| = 1 - sel κ z t := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (sel_mem ..).2)]
    rw [sub_le_iff_le_add]
    simpa [ha, integral_sub (integrable_const _) (integrable_sel κ z), envelope]
      using iso z 1 (.inr rfl)
  have hh := symmetric_bound hκ ENNReal.toReal_nonneg hD hT (fun z => (h z).toReal - j z)
    (fun x y => (ihr x y).sub (ij x y)) hr₀ hr₁
  rw [intervalIntegral.integral_sub (ihr ..) (ij ..)] at hh
  linarith only [hh, hj T hT]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
