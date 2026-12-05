module

public import OAI.Yamabe.Localization.EnergyHypotheses
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Monopole.SpinorLaplacianDef

/-!
The integral of the distance to the regular orbit detects a regular point under the
localization hypotheses.
-/

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Localization.Energy
open Manifolds Monopole
open MeasureTheory Set Filter Topology
open scoped Yamabe.NormedInstances

open Clutching
open TopologicalSpace

section

venues X E
venues Y F

def FreePoint (z : Configuration X) : Prop :=
  ∃ x, ∀ g : SpinGaugeGroup, SpinGaugeGroup.rot g = 1 → SpinGaugeGroup.pos g (z.v x) = z.v x → g = 1

structure AuxiliaryHypotheses (o : Orientation X) (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (z : Configuration X) : Prop where
  good : q.RegularBackground B.rotationBundle
  orient : q.solderForm.orient = o
  ordinary : q = Equation.ordinary B.rotationBundle q.solderForm
  scalar (x) : 0 ≤ q.metric.scalar x
  bundle : B.Regular ⊤
  config : B.SmoothConfig ⊤ z
  op : q.operator B z = 0
  edge (x) : ¬ Inside x → ‖z.v x‖ ≤ 1

def surplus (o : Orientation X) (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (o' : Orientation Y) (B' : Bundle Y SpinGaugeGroup) (z' : Configuration Y) (i : Node) : ℝ :=
  o.integralForm univ (chernWeil B.adjointGaugeBundle z.A i) + o'.integralForm univ (chernWeil B'.adjointGaugeBundle z'.A i) + volumeTarget * target i

def heatFlux (q : Equation X) (z : Configuration X) : ℝ :=
  ∫ x, q.heat z x ∂q.metric.volumeMeasure

end

structure Small (η ε e t : ℝ) : Prop where
  scale : ε ∈ Ioc 0 η
  slack : e ∈ Icc 0 η
  smoothing : Real.exp (-t) ≤ η

structure EstimateConstants (A C L η : ℝ) : Prop where
  A_one : 1 ≤ A
  A_le : A ≤ C
  L_one : 1 ≤ L
  eta_pos : 0 < η
  eta_le : η ≤ 1
  /-- Closed manifold. -/
  closed
      {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace X] [Space X] [Model X E] [MeasurableSpace X]
      [T2Space X] [SecondCountableTopology X] [BorelSpace X]
      [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X]
      {ε e t : ℝ} {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X} :
      Energy.Small η ε e t →
      b.GeometricEstimates (HybridGeometry.torsionTolerance A) C ε e →
      EstimateHypotheses b o q B z A C t →
      charge o B.adjointGaugeBundle ≤ target →
      (regularOrbitIntegral b q z ≤ ε ∨ (b.VanishingTransitionMarker (HybridGeometry.torsionTolerance A) C ε e ∧ Real.exp (-t) ≤ η * ε)) →
      EnergyBounds b q B z L ε ∧ FreePoint z ∧
      (chargeLattice (charge o B.adjointGaugeBundle) → charge o B.adjointGaugeBundle = target) ∧
      (b.FullyCalibrated (HybridGeometry.torsionTolerance A) C ε e →
        q.nabla B z.A z.v = 0 ∧ ∀ x, (b.kahlerData x).distRegularOrbit (q.solderForm x) (z.v x) = 0)
  /-- Boundary problem at two pieces. -/
  pair
      {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace X] [Space X] [Model X E] [MeasurableSpace X]
      [T2Space X] [SecondCountableTopology X] [BorelSpace X]
      [Unparameterized X] [RegularModel X ⊤] [CompactSpace X]
      {Y F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [TopologicalSpace Y] [Space Y] [Model Y F] [MeasurableSpace Y]
      [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y]
      [Unparameterized Y] [RegularModel Y ⊤] [CompactSpace Y]
      {ε e t : ℝ} {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
      {o' : Orientation Y} {q' : Equation Y} {B' : Bundle Y SpinGaugeGroup} {z' : Configuration Y} :
      Energy.Small η ε e t →
      b.GeometricEstimates (HybridGeometry.torsionTolerance A) C ε e →
      EstimateHypotheses b o q B z A C t →
      AuxiliaryHypotheses o' q' B' z' →
      regularOrbitIntegral b q z ≤ ε →
      (∀ i, 0 ≤ surplus o B z o' B' z' i) →
      heatFlux q z + heatFlux q' z' ≤ η * ∑ i, surplus o B z o' B' z' i →
      EnergyBounds b q B z L ε ∧ FreePoint z ∧
      EnergyBounds (HybridGeometry.ordinary q'.metric) q' B' z' L ε ∧
      (∑ i, surplus o B z o' B' z' i) ≤ ε

end Yamabe.Localization.Energy

end

end OAI
