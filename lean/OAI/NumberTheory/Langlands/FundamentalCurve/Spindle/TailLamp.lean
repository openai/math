module

import Mathlib.MeasureTheory.Function.L2Space

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Weak limits with uniform second moment
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BoundedContinuousFunction

namespace TailLamp

variable {I E : Type} [MeasurableSpace E]
variable {U : UFrame I}

/-- An eventual integrated bound. -/
def Bound (U : UFrame I) (μ : I → FiniteMeasure E) (f : E → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in U.f, Integrable f (μ i) ∧ ∫ x, f x ∂(μ i) ≤ C

variable [TopologicalSpace E] [BorelSpace E]
variable {μ : I → FiniteMeasure E} {f : E → ℝ}

omit [TopologicalSpace E] [BorelSpace E] in
lemma bound (h : ∃ C : ℝ, ∀ᶠ i in U.f, Integrable f (μ i) ∧ ∫ x, f x ∂(μ i) ≤ C) :
    Bound U μ f := by
  obtain ⟨c,h⟩ := h
  exact ⟨max 1 c, lt_max_of_lt_left zero_lt_one,
    h.mono fun _ e => ⟨e.1,e.2.trans (le_max_right ..)⟩⟩

lemma tight [T2Space E] [NormalSpace E] (hb : Bound U μ f) (hf : ∀ x, 1 ≤ f x)
    (hc : ∀ b, IsCompact {x | f x ≤ b}) :
    ∃ ν, Tendsto μ U.f (𝓝 ν) := by
  obtain ⟨c,cp,h⟩ := hb
  obtain ⟨u,-,up,hu⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  have k := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
    (⟨c,cp.le⟩) hu (fun n => hc (c/u n)) (.inl inferInstance)
  refine (k.ultrafilter_le_nhds (U.ultra.map μ) (le_principal_iff.mpr ?_)).imp fun _ e => e.2
  refine h.mono fun i e => ⟨?_,fun n => ?_⟩
  · show (μ i).toMeasure.real univ ≤ c
    simpa using (integral_mono (integrable_const 1) e.1 hf).trans e.2
  · have t : (0:ℝ) < u n := up n
    have p := (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x => zero_le_one.trans (hf x)) e.1 (c/u n)).trans e.2
    have p := le_of_mul_le_mul_left (p.trans_eq (div_mul_cancel₀ c t.ne').symm) (div_pos cp t)
    exact p.trans' (measureReal_mono (fun y x => le_of_not_ge (show ¬ f y ≤ c / u n from x)) (measure_ne_top _ _))

variable {ν : FiniteMeasure E}

omit [BorelSpace E] [MeasurableSpace E] in
private def clip (h : Continuous f) (r : ℝ) (hr : 0 ≤ r) : E →ᵇ ℝ where
  toFun x := max (-r) (min r (f x))
  continuous_toFun := continuous_const.max (continuous_const.min h)
  map_bounded' := ⟨2*r, fun x y => by rw [Real.dist_eq]; grind⟩

lemma carry (t : Tendsto μ U.f (𝓝 ν)) (h : Continuous f) (p : ∀ x, 0 ≤ f x)
    (c : ℝ) (cp : 0 ≤ c)
    (b : ∀ᶠ i in U.f, Integrable f (μ i) ∧ ∫ x, f x ∂(μ i) ≤ c) :
    Integrable f ν ∧ ∫ x, f x ∂ν ≤ c := by
  let g (n : ℕ) := clip h n (by positivity)
  have eg n x : g n x = min (n:ℝ) (f x) :=
    max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (le_min (Nat.cast_nonneg n) (p x)))
  have caps n : ∫ x, g n x ∂ν ≤ c :=
    le_of_tendsto (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp t (g n))
      (b.mono fun i u => (integral_mono ((g n).integrable _) u.1 (fun x => by rw [eg]; exact min_le_right ..)).trans u.2)
  have e : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ENNReal.ofReal c := by
    calc
      _ ≤ ∫⁻ x, ⨆ n, ENNReal.ofReal (g n x) ∂ν := by
        refine lintegral_mono fun x => ?_
        obtain ⟨n,hn⟩ := exists_nat_gt (f x)
        exact le_iSup_of_le n (by rw [eg,min_eq_right hn.le])
      _ = ⨆ n, ∫⁻ x, ENNReal.ofReal (g n x) ∂ν := by
        refine lintegral_iSup (fun n => (g n).continuous.measurable.ennreal_ofReal) (fun n m e x => ?_)
        rw [eg,eg]; gcongr
      _ ≤ _ := iSup_le fun n => by
        rw [← ofReal_integral_eq_lintegral_ofReal ((g n).integrable _) (Eventually.of_forall
          fun x => by rw [eg]; exact le_min (Nat.cast_nonneg n) (p x))]
        exact ENNReal.ofReal_le_ofReal (caps n)
  have i : Integrable f ν := by
    refine ⟨h.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall p)]
    exact e.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall p)] at e
  exact ⟨i,(ENNReal.ofReal_le_ofReal_iff cp).mp e⟩

private lemma clamp (x : ℝ) {r : ℝ} (h : 0 < r) :
    ‖x - max (-r) (min r x)‖ ≤ x ^ 2 / r := by
  rw [Real.norm_eq_abs, le_div_iff₀ h, min_def]
  split
  · rw [max_eq_right (by linarith : -r ≤ r), abs_of_nonneg (by linarith : 0 ≤ x-r)]
    nlinarith
  · rw [max_def]
    split
    · simp [sq_nonneg]
    · rw [abs_of_nonpos (by linarith : x - -r ≤ 0)]
      nlinarith

lemma carry_sq (t : Tendsto μ U.f (𝓝 ν)) (h : Continuous f) (b : Bound U μ (fun x => f x ^ 2)) :
    MemLp f 2 ν ∧ Tendsto (fun i => ∫ x, f x ∂(μ i)) U.f (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨c,cp,m⟩ := b
  have b' := carry t (h.pow 2) (fun _ => sq_nonneg _) c cp.le m
  refine ⟨(memLp_two_iff_integrable_sq h.aestronglyMeasurable).2 b'.1,
    Metric.tendsto_nhds.mpr (fun ε ep => ?_)⟩
  let r := c / (ε/3)
  have rp : 0 < r := by unfold r; positivity
  let g := clip h r rp.le
  have tail (v : FiniteMeasure E) (k : Integrable (fun x => f x ^ 2) v ∧ ∫ x, f x ^ 2 ∂v ≤ c) :
      dist (∫ x, f x ∂v) (∫ x, g x ∂v) ≤ ε/3 := by
    have iv := (memLp_two_iff_integrable_sq h.aestronglyMeasurable).2 k.1
    rw [dist_eq_norm_sub, ← integral_sub (iv.integrable (by norm_num)) (g.integrable _)]
    calc
      _ ≤ ∫ x, f x ^ 2 / r ∂v := by
        refine norm_integral_le_of_norm_le (k.1.div_const _) (Eventually.of_forall fun x => ?_)
        exact clamp _ rp
      _ ≤ c / r := by rw [integral_div]; gcongr; exact k.2
      _ = _ := div_div_cancel₀ cp.ne'
  have q := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp t g
  filter_upwards [m,Metric.tendsto_nhds.mp q (ε/3) (by positivity)] with i h₁ h₂
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt (tail _ h₁) h₂)
      ((dist_comm ..).trans_le (tail _ b'))).trans_eq (by ring))

end TailLamp

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
