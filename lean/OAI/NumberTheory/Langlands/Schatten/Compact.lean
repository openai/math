module

public import OAI.NumberTheory.Langlands.Schatten.Columns
public import OAI.NumberTheory.Langlands.Schatten.Products
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # Hilbert–Schmidt operators are compact -/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.Schatten

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

open InnerProductSpace

theorem isCompactOperator_rankOne (y : F) (x : E) :
    IsCompactOperator (rankOne 𝕜 y x) :=
  (isCompactOperator_of_locallyCompactSpace_dom (innerSL 𝕜 x)).clm_comp
    (ContinuousLinearMap.toSpanSingleton 𝕜 y)

variable [CompleteSpace E] [CompleteSpace F] {T : E →L[𝕜] F}

theorem IsHS.isCompactOperator (h : IsHS T) : IsCompactOperator T := by
  refine isCompactOperator_of_tendsto (h.hasSum_rankOne (basis 𝕜 E))
    (Eventually.of_forall fun s => ?_)
  exact Finset.sum_induction _ (fun A : E →L[𝕜] F => IsCompactOperator A)
    (fun _ _ hx hy => hx.add hy) isCompactOperator_zero (fun _ _ => isCompactOperator_rankOne _ _)

theorem IsTraceClass.isCompactOperator (h : IsTraceClass T) : IsCompactOperator T :=
  h.isHS.isCompactOperator

end OAI.NumberTheory.Langlands.Schatten
