module

public import OAI.Yamabe.Localization.EnergyHypotheses
public import OAI.Yamabe.Monopole.SpinorLaplacianDef

namespace OAI

/-! The splice inequalities. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Localization.Energy
open Manifolds Monopole
open MeasureTheory TopologicalSpace
open scoped Yamabe.NormedInstances

/-- Integrated energy inequalities on one piece. -/
def SpliceBounds (A C M ρ L : ℝ) : Prop :=
  ∀ {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [Space X] [Model X E] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X]
    {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X} {t : ℝ}
    {d r : X → ℝ},
    EstimateHypotheses b o q B z A C t → b.CutoffControl (HybridGeometry.torsionTolerance A) C d r →
    (∀ x, ‖z.v x‖ ≤ M) → (∀ x, ‖q.Fplus B z.A x‖ ≤ M) →
    ((actionIntegral b q B z + orbitDistanceIntegral b q z) / L +
        (∫ x, ‖DualityComponents.partB (q.Fplus B z.A x)‖ ^ 2 ∂q.metric.volumeMeasure)
      ≤ (∫ x, b.energyCutoff x ∂b.g.volumeMeasure) + (∫ x, q.heat z x ∂q.metric.volumeMeasure) +
        L * ((∫ x, d x ∂b.g.volumeMeasure) + Real.exp (-t) * regularOrbitIntegral b q z +
          transitionIntegral b q z r ρ)) ∧
    ((∫ x, ‖DualityComponents.partH (q.Fplus B z.A x)‖ ^ 2 ∂q.metric.volumeMeasure)
      ≤ 2 * (∫ x, b.energyCutoff x ∂b.g.volumeMeasure) +
        L * (actionIntegral b q B z + regularOrbitIntegral b q z + (∫ x, d x ∂b.g.volumeMeasure)))

end Yamabe.Localization.Energy

end

end OAI
