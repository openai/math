module

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import OAI.Yamabe.Surgery.Klein.BasicDefinitions
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace OAI

/-!
# Bundling the Klein model tensors as continuous multilinear maps

We do this here to keep the earlier Klein model file purely scalar.
-/

noncomputable section
namespace Yamabe.Surgery.Klein
open scoped ContDiff
local notation "B" => ℝ × ℝ
local notation "Gram" => (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ
local notation "Alternating" => (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ

private def detAlt : Alternating where
  toFun f := det (f 0) (f 1)
  map_update_add' m i x y := by fin_cases i <;> simp [det] <;> ring
  map_update_smul' m i c x := by fin_cases i <;> simp [det] <;> ring
  map_eq_zero_of_eq' v i j e hij := by
    have : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> simp at * <;> first | exact e | exact e.symm
    rw [this]
    unfold det
    ring
  cont := by unfold det; fun_prop

private def dotGram : Gram :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (1 / 3 : ℝ) • (x.smulRight x + y.smulRight y + (x + y).smulRight (x + y))

private theorem dotGram_apply (u v) : dotGram u v = dot u v := by
  simp [dotGram, dot]
  ring

private theorem contDiffOn_T : ContDiffOn ℝ ∞ T D := by
  unfold T
  refine contDiffOn_const.div ?_ ?_
  · refine ContDiffOn.sqrt ?_ ?_
    · unfold dot; fun_prop
    · exact fun x hx => (sub_pos.mpr hx).ne'
  · intro x hx
    exact Real.sqrt_ne_zero'.mpr (sub_pos.mpr hx)

public def gCLM (x : B) : Gram :=
  T x ^ 2 • dotGram + T x ^ 4 • (dotGram x).smulRight (dotGram x)

public def areaAlt (b : Bool) (x : B) : Alternating :=
  ((if b then -1 else 1 : ℝ) * (T x ^ 3 / √3)) • detAlt

public theorem gCLM_apply (x u v : B) : gCLM x u v = g x u v := by
  simp [gCLM, g, dotGram_apply, mul_assoc]

public theorem areaAlt_apply (b) (x) (f) :
    areaAlt b x f = (if b then -1 else 1 : ℝ) * area x (f 0) (f 1) := by
  exact mul_assoc _ _ _

public theorem contDiffOn_gCLM : ContDiffOn ℝ ∞ gCLM D := by
  refine contDiffOn_clm_apply.mpr (fun u => contDiffOn_clm_apply.mpr fun v => ?_)
  simp_rw [gCLM_apply, g]
  have := contDiffOn_T
  unfold dot
  fun_prop

public theorem contDiffOn_areaAlt (b) : ContDiffOn ℝ ∞ (areaAlt b) D :=
  (contDiffOn_const.mul ((contDiffOn_T.pow 3).div_const _)).smul contDiffOn_const

end Yamabe.Surgery.Klein

end

end OAI
