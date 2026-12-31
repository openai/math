module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Liquidity
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open MeasureTheory Filter Set Topology
open scoped ENNReal

private lemma triangle (x : ℝ) :
    liquid (fun t => max (x-t) 0) = ENNReal.ofReal ((max x 0)^2) := by
  rw [liquid]
  rcases le_total x 0 with h|h
  · rw [max_eq_right h]
    have : ∫⁻ t in Ioi 0, ENNReal.ofReal (max (x-t) 0) = 0 := by
      apply (lintegral_congr_ae _).trans lintegral_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [max_eq_right (sub_nonpos.mpr (h.trans (le_of_lt ht))),ENNReal.ofReal_zero]
    rw [this]
    simp
  rw [max_eq_left h, ← Ioc_union_Ioi_eq_Ioi h,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have : ∫⁻ t in Ioi x, ENNReal.ofReal (max (x-t) 0) = 0 := by
    apply (lintegral_congr_ae _).trans lintegral_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [max_eq_right (sub_nonpos.mpr (le_of_lt ht)),ENNReal.ofReal_zero]
  rw [this,add_zero]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero,max_eq_left zero_le]
  have c : Continuous (fun t => x-t) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal c.integrableOn_Ioc]
  · rw [← intervalIntegral.integral_of_le h]
    have a : (∫ t in (0:ℝ)..x, x - t) = ∫ t in (0:ℝ)..x, t := by
      simpa using intervalIntegral.integral_comp_sub_left (a:= (0:ℝ)) (b:=x) (fun t => t) x
    have b : 2 * (∫ t in (0:ℝ)..x, x - t) = x^2 := by
      rw [two_mul]
      nth_rw 2 [a]
      rw [← intervalIntegral.integral_add (c.intervalIntegrable _ _)
        (continuous_id'.intervalIntegrable _ _)]
      simp [sq]
    rw [← b, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact sub_nonneg.mpr ht.2

variable {Ω : Type} [MeasurableSpace Ω]

def tips (μ : Measure Ω) (f : Ω → ℝ) (t : ℝ) := ∫ ω, max (f ω-t) 0 ∂μ

namespace Tips

variable {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)

include hf

lemma integ t : Integrable (fun ω => max (f ω-t) 0) μ :=
  (hf.sub (integrable_const _)).sup (integrable_const _)


omit hf in
private lemma down (x : ℝ) : Antitone (fun t => max (x-t) 0) :=
  fun _ _ h => max_le_max (by gcongr) le_rfl

lemma flow : Flow (tips μ f) where
  nn _ := integral_nonneg fun _ => le_max_right _ _
  anti := fun _ _ h => integral_mono (integ hf _) (integ hf _) (fun ω => down (f ω) h)
  cont := by
    rw [continuous_iff_continuousAt]
    intro t
    apply tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun t => (integ hf t).1) _ (integ hf (t-1))
    · exact .of_forall fun ω => ((continuous_const.sub continuous_id).max
        continuous_const).tendsto t
    · filter_upwards [lt_mem_nhds (show t-1 < t by linarith)] with s hs
      refine .of_forall fun ω => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right ..)]
      exact down _ hs.le

lemma vanishes : Tendsto (tips μ f) atTop (𝓝 0) := by
  rw [← integral_zero Ω ℝ (μ := μ)]
  apply tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun t => (integ hf t).1) _ (integ hf 0)
  · refine .of_forall fun ω => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (f ω)] with t ht
    rw [max_eq_right (sub_nonpos.mpr ht)]
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    refine .of_forall fun ω => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right ..)]
    exact down _ hs

lemma value :
    liquid (tips μ f) = ∫⁻ ω, ENNReal.ofReal ((max (f ω) 0)^2) ∂μ := by
  simp_rw [liquid,tips,ofReal_integral_eq_lintegral_ofReal (integ hf _)
    (.of_forall fun _ => le_max_right ..)]
  rw [lintegral_lintegral_swap,← lintegral_const_mul' _ _ (by simp)]
  · exact lintegral_congr fun ω => triangle (f ω)
  · exact ((hf.1.aemeasurable.comp_snd.sub measurable_fst.aemeasurable).sup
      aemeasurable_const).ennreal_ofReal

lemma finite (h : MemLp (fun ω => max (f ω) 0) 2 μ) : liquid (tips μ f) ≠ ∞ := by
  rw [value hf,← ofReal_integral_eq_lintegral_ofReal h.integrable_sq
    (.of_forall fun _ => sq_nonneg _)]
  simp

lemma double : liquid (fun t => tips μ f t + tips μ (-f) t) =
    ∫⁻ ω, ENNReal.ofReal ((f ω)^2) ∂μ := by
  have m : AEMeasurable (fun ω => (max (f ω) 0)^2) μ :=
    (hf.1.aemeasurable.sup aemeasurable_const).pow_const _
  rw [(flow hf).liquid_add (flow hf.neg), value hf,value hf.neg,
    ← lintegral_add_left' m.ennreal_ofReal]
  exact lintegral_congr fun ω => by
    rcases le_total (f ω) 0 with h|h
    · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]

end Tips
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
