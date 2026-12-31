module

public import OAI.Probability.Langlands.CallSecants

/-!
# Basic call API

Derivatives, secants, asymptotics, reflection, stochastic order.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OAI.Probability.Langlands

open MeasureTheory.Langlands

variable {μ ν : Measure ℝ}

lemma callPayoff_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ callPayoff μ t :=
  integral_nonneg (fun _ ↦ le_max_right _ _)

lemma callPayoff_map {α : Type*} [MeasurableSpace α] {P : Measure α} {X : α → ℝ}
    (hX : AEMeasurable X P) (t : ℝ) :
    callPayoff (P.map X) t = ∫ a, max (X a - t) 0 ∂P :=
  integral_map hX (by fun_prop)

lemma integral_id_map {α : Type*} [MeasurableSpace α] {P : Measure α} {X : α → ℝ}
    (hX : AEMeasurable X P) :
    (∫ x, x ∂(P.map X)) = ∫ a, X a ∂P :=
  integral_map hX (by fun_prop)

lemma integrable_id_map {α : Type*} [MeasurableSpace α] {P : Measure α} {X : α → ℝ}
    (hX : AEMeasurable X P) :
    Integrable id (P.map X) ↔ Integrable X P :=
  integrable_map_measure (by fun_prop) hX

lemma integrable_id_map_neg (h : Integrable id μ) : Integrable id (μ.map Neg.neg) :=
  (integrable_id_map measurable_neg.aemeasurable).mpr h.neg

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

lemma integrable_hinge (h : Integrable id μ) (t : ℝ) :
    Integrable (fun x ↦ max (x - t) 0) μ :=
  (h.sub (integrable_const t)).sup (integrable_const 0)

lemma integrable_hinge_sub (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    Integrable (fun x ↦ max (x-a) 0 - max (x-b) 0) μ := by
  apply (integrable_const |b-a|).mono' (by fun_prop)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs]
  have := le_abs_self (b-a)
  have := neg_le_abs (b-a)
  rw [abs_le]
  cases le_total (x-a) 0 <;> cases le_total (x-b) 0 <;>
    simp only [max_eq_left, max_eq_right, *] <;> constructor <;> linarith

lemma CallSecants.of_sub_eq {f : ℝ → ℝ}
    (h : ∀ a b, f a - f b = ∫ x, max (x-a) 0 - max (x-b) 0 ∂μ) : CallSecants μ f := by
  intro a b hab
  rw [h, neg_mul, neg_mul, ← mul_neg, ← mul_neg, ← smul_eq_mul, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ioi,
    ← integral_indicator_const _ measurableSet_Ioi]
  constructor
  · apply integral_mono ((integrable_const _).indicator measurableSet_Ioi)
      (integrable_hinge_sub ..)
    intro x
    dsimp only
    rcases lt_or_ge a x with hx|hx
    · rw [indicator_of_mem (show x ∈ Ioi a from hx), max_eq_left (sub_nonneg.mpr hx.le)]
      linarith [le_max_left (x-b) 0]
    · rw [indicator_of_notMem (show x ∉ Ioi a from hx.not_gt),
        max_eq_right (sub_nonpos.mpr hx)]
      simpa only [sub_zero] using le_max_right (x-b) 0
  · apply integral_mono (integrable_hinge_sub ..)
      ((integrable_const _).indicator measurableSet_Ioi)
    intro x
    dsimp only
    rcases lt_or_ge b x with hx|hx
    · rw [indicator_of_mem (show x ∈ Ioi b from hx), max_eq_left (sub_nonneg.mpr hx.le)]
      linarith [le_max_left (x-a) 0]
    · rw [indicator_of_notMem (show x ∉ Ioi b from hx.not_gt)]
      exact sub_nonpos.mpr (max_le_max (by linarith) le_rfl)

lemma callSecants_callPayoff (h : Integrable id μ) : CallSecants μ (callPayoff μ) :=
  .of_sub_eq fun a b ↦ (integral_sub (integrable_hinge h a) (integrable_hinge h b)).symm

lemma convexOn_callPayoff (h : Integrable id μ) : ConvexOn ℝ univ (callPayoff μ) :=
  (callSecants_callPayoff h).convexOn

lemma continuous_callPayoff (h : Integrable id μ) : Continuous (callPayoff μ) :=
  (callSecants_callPayoff h).continuous

lemma antitone_callPayoff (h : Integrable id μ) : Antitone (callPayoff μ) :=
  (callSecants_callPayoff h).antitone

lemma measure_ext_of_callPayoff (hμ : Integrable id μ) (hν : Integrable id ν)
    (h : ∀ t, callPayoff μ t = callPayoff ν t) : μ = ν :=
  (callSecants_callPayoff hμ).measure_unique (by rw [funext h]; exact callSecants_callPayoff hν)

lemma callPayoff_sub_reflect (h : Integrable id μ) (t : ℝ) :
    callPayoff μ t - callPayoff (μ.map Neg.neg) (-t) =
      (∫ x, x ∂μ) - μ.real univ * t := by
  change Integrable (fun x ↦ x) μ at h
  have i : Integrable (fun x ↦ max (-x - -t) 0) μ :=
    ((h.neg.sub (integrable_const (-t))).sup (integrable_const 0))
  rw [callPayoff_map measurable_neg.aemeasurable, callPayoff,
    ← integral_sub (integrable_hinge h _) i,
    ← smul_eq_mul, ← integral_const, ← integral_sub h (integrable_const t)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change max (x-t) 0 - max (-x - -t) 0 = x-t
  rw [show -x - -t = -(x-t) by ring]
  exact posPart_sub_negPart (x-t)

lemma tendsto_callPayoff_atTop (h : Integrable id μ) :
    Tendsto (callPayoff μ) atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := μ)]
  unfold callPayoff
  apply tendsto_integral_filter_of_dominated_convergence _ _
    _ (integrable_hinge h 0)
  · apply Eventually.of_forall
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop x] with t ht
    exact (max_eq_right (sub_nonpos.mpr ht)).symm
  · exact Eventually.of_forall fun t ↦ (integrable_hinge h t).1
  · filter_upwards [eventually_ge_atTop 0] with t ht
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (by linarith) le_rfl

lemma tendsto_callPayoff_add_atBot (h : Integrable id μ) :
    Tendsto (fun t ↦ callPayoff μ t + μ.real univ * t) atBot (𝓝 (∫ x, x ∂μ)) := by
  have ht : Tendsto (fun t ↦ callPayoff (μ.map Neg.neg) (-t) + (∫ x, x ∂μ))
      atBot (𝓝 (∫ x, x ∂μ)) := by
    simpa only [zero_add, Function.comp_apply] using
      ((tendsto_callPayoff_atTop (integrable_id_map_neg h)).comp
        tendsto_neg_atBot_atTop).add_const (∫ x, x ∂μ)
  exact ht.congr fun t ↦ by linarith [callPayoff_sub_reflect h t]

lemma callPayoff_le_of_real_Ioi_le (hμ : Integrable id μ) (hν : Integrable id ν)
    (h : ∀ x, μ.real (Ioi x) ≤ ν.real (Ioi x)) (t : ℝ) :
    callPayoff μ t ≤ callPayoff ν t := by
  rw [← sub_zero (callPayoff μ t), ← sub_zero (callPayoff ν t)]
  apply le_of_tendsto_of_tendsto ((tendsto_callPayoff_atTop hμ).const_sub _)
    ((tendsto_callPayoff_atTop hν).const_sub _)
  filter_upwards [eventually_ge_atTop t] with s hs
  rw [(callSecants_callPayoff hμ).sub_eq_integral, (callSecants_callPayoff hν).sub_eq_integral]
  exact intervalIntegral.integral_mono hs (antitone_real_Ioi μ).intervalIntegrable
    (antitone_real_Ioi ν).intervalIntegrable h

lemma integral_id_le_of_callPayoff_le (hμ : Integrable id μ) (hν : Integrable id ν)
    (hm : μ.real univ = ν.real univ) (h : ∀ t, callPayoff μ t ≤ callPayoff ν t) :
    (∫ x, x ∂μ) ≤ ∫ x, x ∂ν := by
  apply le_of_tendsto_of_tendsto' (tendsto_callPayoff_add_atBot hμ)
    (tendsto_callPayoff_add_atBot hν)
  intro t
  rw [hm]
  gcongr
  exact h _

lemma integral_id_le_of_real_Ioi_le (hμ : Integrable id μ) (hν : Integrable id ν)
    (hm : μ.real univ = ν.real univ) (h : ∀ x, μ.real (Ioi x) ≤ ν.real (Ioi x)) :
    (∫ x, x ∂μ) ≤ ∫ x, x ∂ν :=
  integral_id_le_of_callPayoff_le hμ hν hm (callPayoff_le_of_real_Ioi_le hμ hν h)

lemma integral_id_le_of_real_Ici_le (hμ : Integrable id μ) (hν : Integrable id ν)
    (hm : μ.real univ = ν.real univ) (h : ∀ x, μ.real (Ici x) ≤ ν.real (Ici x)) :
    (∫ x, x ∂μ) ≤ ∫ x, x ∂ν :=
  integral_id_le_of_real_Ioi_le hμ hν hm (forall_real_Ici_le_iff_Ioi.mp h)

lemma setIntegral_id_eq_callPayoff_add (h : Integrable id μ) (t : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) (h₁ : Ioi t ⊆ s) (h₂ : s ⊆ Ici t) :
    (∫ x in s, x ∂μ) = callPayoff μ t + μ.real s * t := by
  have i : Integrable (fun x ↦ x) (μ.restrict s) := h.restrict
  rw [← sub_eq_iff_eq_add, ← smul_eq_mul, ← setIntegral_const, ← integral_sub i
    (integrable_const t), ← integral_indicator hs, callPayoff]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, max_eq_left (sub_nonneg.mpr (show t ≤ x from h₂ hx))]
  · have xt : x ≤ t := le_of_not_gt (fun h ↦ hx (h₁ h))
    rw [indicator_of_notMem hx, max_eq_right (sub_nonpos.mpr xt)]

lemma integral_Ici_id (h : Integrable id μ) (t : ℝ) :
    (∫ x in Ici t, x ∂μ) = callPayoff μ t + μ.real (Ici t) * t :=
  setIntegral_id_eq_callPayoff_add h t measurableSet_Ici Ioi_subset_Ici_self Subset.rfl

lemma integral_Ioi_id (h : Integrable id μ) (t : ℝ) :
    (∫ x in Ioi t, x ∂μ) = callPayoff μ t + μ.real (Ioi t) * t :=
  setIntegral_id_eq_callPayoff_add h t measurableSet_Ioi Subset.rfl Ioi_subset_Ici_self

lemma callPayoff_add_measure (hμ : Integrable id μ) (hν : Integrable id ν) (t : ℝ) :
    callPayoff (μ + ν) t = callPayoff μ t + callPayoff ν t :=
  integral_add_measure (integrable_hinge hμ t) (integrable_hinge hν t)

lemma callPayoff_smul_measure (μ : Measure ℝ) (c : ℝ≥0∞) (t : ℝ) :
    callPayoff (c • μ) t = c.toReal * callPayoff μ t :=
  integral_smul_measure ..

lemma callPayoff_dirac (x t : ℝ) : callPayoff (Measure.dirac x) t = max (x-t) 0 :=
  integral_dirac _ _

lemma callPayoff_map_add_const (μ : Measure ℝ) (a t : ℝ) :
    callPayoff (μ.map (· + a)) t = callPayoff μ (t-a) := by
  rw [callPayoff_map (by fun_prop), callPayoff]
  simp only [sub_sub_eq_add_sub]

lemma callPayoff_map_mul (μ : Measure ℝ) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    callPayoff (μ.map (a * ·)) (a*t) = a * callPayoff μ t := by
  rw [callPayoff_map (by fun_prop), callPayoff, ← integral_const_mul]
  simp only [mul_max_of_nonneg _ _ ha, mul_zero, mul_sub]

end OAI.Probability.Langlands
