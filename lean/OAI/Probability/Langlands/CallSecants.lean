module

public import OAI.MeasureTheory.Langlands.Tail
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convex functions with slopes a prescribed tail

We only need the weak condition with both endpoints using strict tails.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OAI.Probability.Langlands

/-- Secant slopes lie between minus the strict tails at either endpoint. -/
def CallSecants (μ : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃a b⦄, a < b → -μ.real (Ioi a) * (b-a) ≤ f b - f a ∧ f b - f a ≤ -μ.real (Ioi b) * (b-a)

namespace CallSecants

open MeasureTheory.Langlands

variable {μ : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ}

lemma slope_lower (h : CallSecants μ f) (hab : a < b) :
    -μ.real (Ioi a) ≤ slope f a b := by
  rw [slope_def_field]; exact (le_div_iff₀ (sub_pos.mpr hab)).mpr (h hab).1

lemma slope_upper (h : CallSecants μ f) (hab : a < b) :
    slope f a b ≤ -μ.real (Ioi b) := by
  rw [slope_def_field]; exact (div_le_iff₀ (sub_pos.mpr hab)).mpr (h hab).2

lemma convexOn (h : CallSecants μ f) : ConvexOn ℝ univ f := by
  apply convexOn_of_slope_mono_adjacent convex_univ
  intro a b c _ _ hab hbc
  rw [← slope_def_field, ← slope_def_field]
  exact (h.slope_upper hab).trans (h.slope_lower hbc)

lemma antitone (h : CallSecants μ f) : Antitone f :=
  antitone_iff_forall_lt.mpr fun _ _ hab ↦ sub_nonpos.mp ((h hab).2.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr measureReal_nonneg) (sub_nonneg.mpr hab.le)))

variable [IsFiniteMeasure μ]

lemma of_closed (h : ∀ ⦃a b⦄, a < b →
    -μ.real (Ioi a) * (b-a) ≤ f b - f a ∧ f b - f a ≤ -μ.real (Ici b) * (b-a)) :
    CallSecants μ f :=
  fun _ _ hab ↦ ⟨(h hab).1, (h hab).2.trans (mul_le_mul_of_nonneg_right
    (neg_le_neg (measureReal_mono Ioi_subset_Ici_self)) (sub_nonneg.mpr hab.le))⟩

lemma lipschitzWith (h : CallSecants μ f) :
    LipschitzWith (μ univ).toNNReal f := by
  apply LipschitzWith.of_dist_le_mul
  suffices H : ∀ ⦃x y⦄, x < y → dist (f x) (f y) ≤ μ.real univ * dist x y by
    intro x y
    rcases lt_trichotomy x y with hxy|rfl|hyx
    · exact H hxy
    · simp
    · rw [dist_comm, dist_comm x]; exact H hyx
  intro x y hxy
  rw [dist_comm x, Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy),
    abs_of_nonneg (sub_nonneg.mpr (h.antitone hxy.le))]
  have m := mul_le_mul_of_nonneg_right (measureReal_mono (μ := μ) (subset_univ (Ioi x)))
    (sub_nonneg.mpr hxy.le)
  linarith [(h hxy).1]

lemma continuous (h : CallSecants μ f) : Continuous f := h.lipschitzWith.continuous

lemma upper_closed (h : CallSecants μ f) (hab : a < b) :
    f b - f a ≤ -μ.real (Ici b) * (b-a) := by
  have hl : Tendsto (fun c ↦ c) (𝓝[<] b) (𝓝 b) := nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto ((h.continuous.tendsto b |>.comp hl).sub_const (f a))
    ((tendsto_real_Ioi_left μ b).neg.mul (hl.sub_const a))
  filter_upwards [hl.eventually (lt_mem_nhds hab)] with c hac
  exact (h hac).2

lemma right (h : CallSecants μ f) (a : ℝ) :
    HasDerivWithinAt f (-μ.real (Ioi a)) (Ioi a) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_real_Ioi_right μ a).neg
  · filter_upwards [self_mem_nhdsWithin] with _ hb using h.slope_lower hb
  · filter_upwards [self_mem_nhdsWithin] with _ hb using h.slope_upper hb

lemma left (h : CallSecants μ f) (b : ℝ) :
    HasDerivWithinAt f (-μ.real (Ici b)) (Iio b) b := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_real_Ioi_left μ b).neg tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with a ha
    rw [slope_comm]; exact h.slope_lower ha
  · filter_upwards [self_mem_nhdsWithin] with a ha
    rw [slope_comm, slope_def_field]
    exact (div_le_iff₀ (sub_pos.mpr ha)).mpr (h.upper_closed ha)

lemma sub_eq_integral (h : CallSecants μ f) (a b : ℝ) :
    f a - f b = ∫ x in a..b, μ.real (Ioi x) := by
  have h' : (∫ x in a..b, -μ.real (Ioi x)) = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right h.continuous.continuousOn
      (fun _ _ ↦ h.right _) ((antitone_real_Ioi μ).intervalIntegrable).neg
  rw [intervalIntegral.integral_neg, neg_eq_iff_eq_neg, neg_sub] at h'
  exact h'.symm

lemma measure_unique {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : CallSecants μ f) (h' : CallSecants ν f) : μ = ν :=
  measure_ext_of_real_Ioi fun a ↦ neg_injective <|
    ((h.right a).derivWithin (uniqueDiffWithinAt_Ioi _)).symm.trans
      ((h'.right a).derivWithin (uniqueDiffWithinAt_Ioi _))

end CallSecants

end OAI.Probability.Langlands
