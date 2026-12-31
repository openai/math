module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FiniteBase

/-!
# Finite experiments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal Pointwise

structure FiniteExperiment (D : Type) [Group D] [TopologicalSpace D]
    [MeasurableSpace D] [Setup D] extends Experiments D where
  ordinary : toExperiments.Ordinary
  branched : toExperiments.Branched

/-- Fusion input to state recovery. For two vertices at price one,
incoming readings to the two vertices coincide up to rotation. -/
def FusionResult : Prop :=
  ∀ {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] [AtPrime D]
    (E : FiniteExperiment D) {I : Type} [Finite I]
    (z : I → ℝ) (_ : ∀ i, 0 < z i) (i j) (_ : i ≠ j) (_ : z i = 1) (_ : z j = 1)
    (ω : (E.atPrice z).space),
    ∃ l : kerTime D, ∀ k, k ≠ i → k ≠ j → ∀ f : D → ℝ, NTest univ f →
      (E.atPrice z).score k j f ω = (E.atPrice z).score k i (fun x => f (x * (l:D))) ω

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
