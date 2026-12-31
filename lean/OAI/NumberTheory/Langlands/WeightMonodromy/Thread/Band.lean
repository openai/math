module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Seal
public import OAI.NumberTheory.Langlands.Tensor.WidthAPI
import OAI.NumberTheory.Langlands.Tensor.WidthBasic
import OAI.NumberTheory.Langlands.Tensor.GaussianMore
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # The clear-view property by Gaussian width -/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor

open scoped Pointwise
open Filter Topology Classical

public lemma width_ends (r : ℝ) (s : Finset Space) (hs : s.Nonempty) :
    meanWidth (ends r s) = |r| + meanWidth s := by
  have e : ends r s = ({0,pt r 0} : Finset Space) + s := by
    ext
    simp only [ends,Finset.mem_union,Finset.mem_image,Finset.mem_add,Finset.mem_insert,
      Finset.mem_singleton,or_and_right,exists_or,exists_eq_left,zero_add]
    simp
  rw [e,meanWidth_add (by simp) hs,meanWidth_zero_pair,pt_axis_norm]

open ProbabilityTheory MeasureTheory in
private lemma bounded (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ C : ℝ, ∀ (s : Finset E) (r : ℝ), 0 ≤ r → (∀ x ∈ s, ‖x‖ ≤ r) → meanWidth s ≤ C * r := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  refine ⟨Real.sqrt (2 * Real.pi) * ∫ x, ‖x‖ ∂(stdGaussian E), fun s r hr h => ?_⟩
  rw [meanWidth_eq,mul_assoc,←integral_mul_const]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact integral_mono (integrable_suppFun s)
    (IsGaussian.integrable_id.norm.mul_const r)
    (fun u => (le_abs_self _).trans (abs_suppFun_le hr h u))

public lemma tendsto_width_sites :
    Tendsto (fun i : Index => meanWidth i.sites / i.s) omega.f (𝓝 0) := by
  obtain ⟨C,h⟩ := bounded Space
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := C)).div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_s))
    (fun i => div_nonneg (meanWidth_nonneg _) i.s_pos.le) (fun i => ?_)
  refine (div_le_div_of_nonneg_right
    (h i.sites _ (Real.sqrt_nonneg _) i.sites_bound) i.s_pos.le).trans_eq ?_
  change C * Real.sqrt i.s / i.s = C / Real.sqrt i.s
  rw [div_eq_div_iff i.s_pos.ne' (Real.sqrt_pos.mpr i.s_pos).ne',
    mul_assoc,Real.mul_self_sqrt i.s_pos.le]

namespace Thermal

public theorem clearAPI [WidthAPI] : ClearAPI where
  clear a J hJ := by
    have h := tendsto_width_sites.const_add J
    rw [add_zero] at h
    apply h.congr
    intro i
    rw [Scenario.band,
      (a.law i).toLaw.width_eq (a.side i) (a.law i).gap_eq,
      width_ends _ _ ⟨_,i.zero_mem⟩,
      abs_of_nonneg (mul_nonneg i.s_pos.le hJ),add_div,mul_div_cancel_left₀ _ i.s_pos.ne']

end Thermal
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
