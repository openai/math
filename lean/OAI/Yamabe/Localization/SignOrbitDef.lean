module

public import OAI.Yamabe.Localization.EnergyHypotheses

namespace OAI

/-!
# Orbit estimates: interface

Use only energy geometry hypotheses and a pointwise bound on the matter field.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Localization.Energy
open Manifolds Monopole MeasureTheory
open scoped Yamabe.NormedInstances

def OrbitBounds (A C H ρ L : ℝ) : Prop :=
  ∀ {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [Space X] [Model X E] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [RegularModel X ⊤] [CompactSpace X]
    {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
    {t ν ε e : ℝ} {d r : X → ℝ},
    EstimateHypotheses b o q B z A C t →
    b.CutoffEstimates ν C ε e d r →
    (∀ x, ‖z.v x‖ ≤ H) →
    0 < ε →
    0 ≤ e →
    let R := transitionIntegral b q z r ρ
    let G := regularOrbitIntegral b q z
    let D := orbitDistanceIntegral b q z
    let K := actionIntegral b q B z
    let T := D + K + ∫ x, d x ∂b.g.volumeMeasure
    R ≤ L * G ∧
    R ≤ L * (e / ε) * (G + K) ^ 2 ∧
    (T ≤ ε / L → G ≤ L * T)

end Yamabe.Localization.Energy

end

end OAI
