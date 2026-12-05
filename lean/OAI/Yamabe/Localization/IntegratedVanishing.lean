module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace OAI

/-!
# Infinitesimal vanishing from an integrated inequality

Keeps track only of a nonnegative test field A manifestly continuous;
no measurability of residuals is needed, using their uniform bound.
-/

public section
open Filter Set Topology MeasureTheory

namespace Yamabe.Localization.InitialSolution.Exact

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem residual_small (R dR : ℝ → X → V)
    (h0 : R 0 = 0) (h1 : dR 0 = 0)
    (hd : ∀ t x, HasDerivAt (fun s => R s x) (dR t x) t)
    (hc : Continuous (fun p : ℝ × X => ‖dR p.1 p.2‖))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, ‖R t x‖ ≤ ε * t := by
  have h : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set X), ‖dR s x‖ ≤ ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    exact hc.continuousAt.eventually (ge_mem_nhds (by simpa [h1]))
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht x
  suffices ‖R t x - R 0 x‖ ≤ ε * (t - 0) by simpa [h0]
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => R s x) (f' := fun s => dR s x)
    (fun s _ => (hd s x).hasDerivWithinAt) ?_ t ⟨ht.1.le, le_rfl⟩
  intro s hs
  apply hh _ x (mem_univ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
  exact hs.2.trans ht.2

variable [MeasurableSpace X]

/-- Existence of an integrable majorant with nonpositive integral.
So the integral is ≤0 as soon as f is continuous (compact base). -/
def NonpositiveMajorant (μ : Measure X) (f : X → ℝ) : Prop :=
  ∃ g : X → ℝ, Integrable g μ ∧ (∫ x, g x ∂μ) ≤ 0 ∧ ∀ x, f x ≤ g x

omit [TopologicalSpace X] [CompactSpace X] in
lemma NonpositiveMajorant.mono {μ : Measure X} {f f' : X → ℝ} (h : NonpositiveMajorant μ f)
    (hle : ∀ x, f' x ≤ f x) : NonpositiveMajorant μ f' := by
  obtain ⟨g, hg, hg0, hh⟩ := h
  exact ⟨g, hg, hg0, fun x => (hle x).trans (hh x)⟩

omit [TopologicalSpace X] [CompactSpace X] in
lemma nonpositiveMajorant_of_div_compensated (μ : Measure X) [IsFiniteMeasure μ]
    (f j w : X → ℝ) (hj : Integrable j μ) (hw : Integrable w μ)
    (hj0 : (∫ x, j x ∂μ) = 0)
    (hw0 : μ.real univ ≤ ∫ x, w x ∂μ)
    (h : ∀ x, f x ≤ 1 + j x - w x) :
    NonpositiveMajorant μ f := by
  refine ⟨_, ((integrable_const _).add hj).sub hw, ?_, h⟩
  rw [integral_sub' ((integrable_const _).add hj) hw, integral_add' (integrable_const _) hj,
    hj0, add_zero, integral_const, smul_eq_mul, mul_one]
  exact sub_nonpos.mpr hw0

variable [OpensMeasurableSpace X]

lemma force (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (R dR : ℝ → X → V)
    (h0 : R 0 = 0) (h1 : dR 0 = 0)
    (hd : ∀ t x, HasDerivAt (fun s => R s x) (dR t x) t)
    (hc : Continuous (fun p : ℝ × X => ‖dR p.1 p.2‖))
    {c C : ℝ} (cp : 0 < c) (Cp : 0 ≤ C)
    (A : X → ℝ) (ha : Continuous A) (hn : ∀ x, 0 ≤ A x)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), NonpositiveMajorant μ fun x => c * (t^2 * A x) - C * ‖R t x‖^2) :
    ∀ x, A x = 0 := by
  intro x
  have hai : Integrable A μ :=
    ha.integrable_of_hasCompactSupport (.of_compactSpace _)
  by_contra hx
  have hp : 0 < c * ∫ x, A x ∂μ :=
    mul_pos cp (integral_pos_of_integrable_nonneg_nonzero ha hai hn hx)
  have ht : Tendsto (fun ε : ℝ => μ.real univ * (C * ε^2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => μ.real univ * (C * ε^2)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply hp.not_ge
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨t, ht, hr, g, hg, hg0, hh⟩ := (eventually_mem_nhdsWithin.and
    ((residual_small R dR h0 h1 hd hc ε hε).and (h.filter_mono nhdsWithin_le_nhds))).exists
  have ht : 0 < t := ht
  have hm : (∫ x, c * (t^2 * A x) - C * (ε * t)^2 ∂μ) ≤ 0 := by
    refine le_trans (integral_mono ?_ hg ?_) hg0
    · exact ((hai.const_mul _).const_mul _).sub (integrable_const _)
    · intro x
      apply le_trans _ (hh x)
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hr x) _) Cp) _
  rw [integral_sub ((hai.const_mul _).const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, sub_nonpos] at hm
  apply (mul_le_mul_iff_right₀ (show 0 < t^2 from sq_pos_of_pos ht)).mp
  rwa [mul_left_comm (t^2) c, mul_left_comm (t^2) (μ.real univ), mul_left_comm (t^2) C,
    mul_comm (t^2) (ε^2), ← mul_pow]

end Yamabe.Localization.InitialSolution.Exact

end

end OAI
