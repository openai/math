module

public import OAI.NumberTheory.Langlands.DyadicKMAPI
import OAI.NumberTheory.Langlands.LMS.KM.DyadicKMProof
import OAI.NumberTheory.Langlands.LMS.DichotomyClosure
import OAI.NumberTheory.Langlands.LMS.RevalueClosure
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.LMS.ConvolutionClosure
import OAI.Probability.Langlands.QuantileLimit
import Mathlib.MeasureTheory.Function.L2Space

namespace OAI.NumberTheory.Langlands.LMS

open Probability.Langlands

open Filter Topology _root_.MeasureTheory

attribute [local instance] completionTheory dichotomyAPI

private theorem continuousMoments : KM.ContinuousMoments := by
  rintro ι l M m iM im hM hm hc - hor f cf ⟨c,hf⟩
  have mass : Tendsto (fun i => (M i).real Set.univ) l (𝓝 (m.real Set.univ)) := by
    simp only [probReal_univ]
    exact tendsto_const_nhds
  rcases hor with hs | ⟨r,h₁,h₂⟩
  · exact tendsto_integral_of_call_sq (fun i => (hM i).integrable_sq) hm.integrable_sq
      mass hc hs cf hf
  · exact tendsto_integral_of_call_compact (s := Set.Icc (-r) r) isCompact_Icc
      (fun i => (h₁ i).mono fun _ h => abs_le.mp h)
      (h₂.mono fun _ h => abs_le.mp h) mass hc cf

public theorem dyadicKMAPI : DyadicKMAPI := KM.api continuousMoments convolutionAPI

end OAI.NumberTheory.Langlands.LMS
