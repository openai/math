module

public import OAI.Yamabe.Localization.ScalarBootstrap
public import OAI.Yamabe.Localization.DetectionBounds
public import OAI.Yamabe.Localization.SignOrbitDef
public import OAI.Yamabe.Localization.EnergySpliceDef
public import OAI.Yamabe.Monopole.CalibrationProjection

namespace OAI

/-!
Integrated energy terms for the localization estimates.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Localization.Energy.Bootstrap

open Manifolds Monopole Clutching
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Yamabe.NormedInstances

section

venues X E

structure Bounded (q : Equation X) (B : Bundle X SpinGaugeGroup) (z : Configuration X) (L : ℝ) :
    Prop where
  spin (x) : ‖z.v x‖ ≤ L
  sd (x) : ‖q.Fplus B z.A x‖ ≤ L

end

def APriori (A C L : ℝ) : Prop :=
  ∀ {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [Space X] [Model X E] [MeasurableSpace X]
    [T2Space X] [SecondCountableTopology X] [BorelSpace X]
    [Unparameterized X] [RegularModel X ⊤] [CompactSpace X]
    {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
    {t : ℝ},
    EstimateHypotheses b o q B z A C t → Bounded q B z L

def ClampBound (L H : ℝ) : Prop :=
  ∀ {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [Space X] [Model X E] [MeasurableSpace X]
    [T2Space X] [SecondCountableTopology X] [BorelSpace X]
    [Unparameterized X] [RegularModel X ⊤] [CompactSpace X]
    {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
    {t : ℝ}
    {A C : ℝ},
    EstimateHypotheses b o q B z A C t → Bounded q B z L →
    (∫ x, b.energyCutoff x ∂b.g.volumeMeasure) ≤ volumeTarget + 1 → regularOrbitIntegral b q z ≤ H

def Detect (η : ℝ) : Prop :=
  ∀ {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [Space X] [Model X E] [MeasurableSpace X]
    [T2Space X] [SecondCountableTopology X] [BorelSpace X]
    [Unparameterized X] [RegularModel X ⊤] [CompactSpace X]
    {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
    {t : ℝ}
    {A C : ℝ},
    EstimateHypotheses b o q B z A C t →
    volumeTarget / 2 ≤ (∫ x, b.energyCutoff x ∂b.g.volumeMeasure) →
    regularOrbitIntegral b q z ≤ η → FreePoint z

structure BootstrapConstants (A C : ℝ) where
  L : ℝ
  ρ : ℝ
  P : ℝ
  Q : ℝ
  H : ℝ
  η : ℝ
  hA : 1 ≤ A
  hC : A ≤ C
  hL : 1 ≤ L
  hQ : 1 ≤ Q
  pos : 0 < η
  le : η ≤ 1
  apriori : APriori A C L
  splice : SpliceBounds A C L ρ P
  orbit : OrbitBounds A C L ρ Q
  clamp : ClampBound L H
  detect : Detect η
  works : IntegralTerms.BootstrapEstimate P Q H η

structure ChargeTerms extends IntegralTerms where
  asd : ℝ
  cw : Node → ℝ

namespace ChargeTerms

instance : Add ChargeTerms where
  add a b := ⟨a.toIntegralTerms + b.toIntegralTerms, a.asd + b.asd, a.cw + b.cw⟩

def surplus (a : ChargeTerms) (i : Node) : ℝ :=
  a.cw i + volumeTarget * target i

structure Balance (a : ChargeTerms) : Prop where
  asd : 0 ≤ a.asd
  total : ∑ i, a.cw i = a.sdB + a.sdH - a.asd
  b : a.cw (some 1) ≤ a.sdB
  h : (∑ i, a.cw i) - a.cw (some 1) ≤ a.sdH

variable {A C : ℝ}

structure Contribution (a : ChargeTerms) (s : BootstrapConstants A C) (t : ℝ) : Prop where
  spliced : a.IntegratedBounds s.P (Real.exp (-t))
  balance : a.Balance

structure MassAndErrorBounds (a : ChargeTerms) (η w : ℝ) : Prop where
  mass : a.mass ≤ volumeTarget + η * w
  transitionError : a.transitionError ≤ η * w

structure SmallIntegrals (a : ChargeTerms) (w : ℝ) : Prop where
  action : a.action ≤ w
  clamp : a.clamp ≤ w / 2
  asd : a.asd ≤ w

end ChargeTerms

venues X E

def entry (b : HybridGeometry X) (o : Orientation X) (q : Equation X)
    (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (d r : X → ℝ) (ρ : ℝ) : ChargeTerms where
  mass := ∫ x, b.energyCutoff x ∂b.g.volumeMeasure
  heat := heatFlux q z
  transitionError := ∫ x, d x ∂b.g.volumeMeasure
  action := actionIntegral b q B z
  loss := orbitDistanceIntegral b q z
  clamp := regularOrbitIntegral b q z
  transition := transitionIntegral b q z r ρ
  sdB := ∫ x, ‖DualityComponents.partB (q.Fplus B z.A x)‖ ^ 2 ∂q.metric.volumeMeasure
  sdH := ∫ x, ‖DualityComponents.partH (q.Fplus B z.A x)‖ ^ 2 ∂q.metric.volumeMeasure
  asd := ∫ x, ‖q.Fminus B z.A x‖ ^ 2 ∂q.metric.volumeMeasure
  cw i := o.integralForm univ (chernWeil B.adjointGaugeBundle z.A i)

end Yamabe.Localization.Energy.Bootstrap

end

end OAI
