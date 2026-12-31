module

public import OAI.NumberTheory.Langlands.Tensor.Rules
public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison
public import Mathlib.Analysis.Normed.Module.Basic

/-! # Choosing minimal spectral systems on Euclidean spaces -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

/-- Minimal subject to the metric and monotonicity. -/
structure Price.ModularMinimal {X K : Type} [PseudoMetricSpace X] [Field K]
    (p : Price X K) (R : Comparisons K) : Prop extends MetricLaw p .trivial where
  respects : p.Respects R
  minimal : ∀ {q : Price X K}, q.MetricLaw .trivial → q.Respects R → q ≤ p → q = p

class ModularMinimalAPI : Prop where
  minimal : ∀ {X K} [PseudoMetricSpace X] [Field K]
    {R : Comparisons K} {p : Price X K},
    p.MetricLaw .trivial → p.Respects R →
      ∃ q : Price X K, q.ModularMinimal R ∧ q ≤ p
  homogeneous : ∀ {X K} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Field K]
    {R : Comparisons K} {p : Price X K},
    p.ModularMinimal R → p.Homogeneous

alias Price.MetricLaw.modularMinimal := ModularMinimalAPI.minimal
alias Price.ModularMinimal.homogeneous := ModularMinimalAPI.homogeneous

end OAI.NumberTheory.Langlands.Tensor
