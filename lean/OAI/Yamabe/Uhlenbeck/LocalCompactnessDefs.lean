module

public import OAI.Yamabe.Uhlenbeck.AugmentedDefs
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Manifolds.FilterLimit.Space
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity

namespace OAI

/-!
Two local estimates control convergence modulo gauge on balls and extension over a puncture.
-/

@[expose] public section
noncomputable section

set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.Uhlenbeck
open Monopole Manifolds Set

open Metric MeasureTheory Filter Topology

namespace LocalCompactness

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- Inputs on a ball or punctured ball. Energy here is normalized
using the component norm on the anti-self-dual curvature.
Thus the integrand is twice the ordinary ASD squared norm. -/
structure SmallEnergySolution (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) (ε C : ℝ)
    (q : AugmentedEquation E4 W) (B : Bundle E4 SpinGaugeGroup) (z : Configuration E4) (y : E4 → W)
    (s : Set E4) : Prop where
  rot : B.rotationBundle = 1
  solves : q.Solves B ρ z y s
  bv : ∀ x ∈ s, ‖z.v x‖ ≤ C
  bw : ∀ x ∈ s, ‖y x‖ ≤ C
  energy : ∀ K, IsCompact K → K ⊆ s →
    (∫ x in K, ‖q.Fminus B z.A x‖ ^ 2 ∂q.metric.volumeMeasure) ≤ ε

/-- Gauge relating the inputs to some better-controlled fields. -/
structure InGauge (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) (B : Bundle E4 SpinGaugeGroup)
    (z : Configuration E4) (y : E4 → W)
    (k : E4 → SpinGaugeGroup) (z' : Configuration E4) (y' : E4 → W) (s : Set E4) : Prop where
  iso : B.SmoothBundleMapOn 1 ⊤ k s
  rot : ∀ x, SpinGaugeGroup.rot (k x) = 1
  conf : EqOn (B.act 1 k z) z' s
  aux : EqOn (fun x ↦ ρ (k x) (y x)) y' s

/-- local small energy estimates for augmented systems. -/
structure Estimates (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) (ε : ℝ) : Prop where
  pos : 0 < ε
  /-- Compactness: in suitable gauges locally, smooth extension over the ultrafilter. -/
  cloud {I : Type} (U : Ultrafilter I)
    (orth : ∀ k v, ‖ρ k v‖ = ‖v‖)
    {q : AugmentedEquation (FilterLimit U.toFilter × E4) W} {s : Set (FilterLimit U.toFilter × E4)}
    (hs : s ∈ 𝓝 (.limitPoint, 0))
    (hq : q.RegularBackgroundOn 1 ρ s)
    (hθ : q.solderForm (.limitPoint, 0) = .id ℝ E4)
    {r C : ℝ} (hr : 0 < r)
    {B : I → Bundle E4 SpinGaugeGroup} {z : I → Configuration E4} {y : I → E4 → W}
    (inp : ∀ᶠ i in (U : Filter I),
      SmallEnergySolution ρ ε C (q.slice (FilterLimit.at i)) (B i) (z i) (y i) (ball 0 r)) :
    ∃ (r' : ℝ) (z' : Configuration (FilterLimit U.toFilter × E4))
      (y' : FilterLimit U.toFilter × E4 → W) (k : I → E4 → SpinGaugeGroup),
      0 < r' ∧ r' ≤ r ∧ (1 : Bundle _ SpinGaugeGroup).SmoothConfigAt ⊤ z' (.limitPoint, 0) ∧ SmoothAt ⊤ y' (.limitPoint, 0) ∧
      ∀ᶠ i in (U : Filter I),
        InGauge ρ (B i) (z i) (y i) (k i)
          (z' ∘ (.at i, ·)) (y' ∘ (.at i, ·)) (ball 0 r')
  /-- Removability: in suitable gauge locally, smooth extension across a puncture. -/
  puncture
    (orth : ∀ k v, ‖ρ k v‖ = ‖v‖)
    {q : AugmentedEquation E4 W} {s : Set E4} (hs : s ∈ 𝓝 0)
    (hq : q.RegularBackgroundOn 1 ρ s)
    (hθ : q.solderForm 0 = .id ℝ E4)
    {r C : ℝ} (hr : 0 < r)
    {B : Bundle E4 SpinGaugeGroup} {z : Configuration E4} {y : E4 → W}
    (inp : SmallEnergySolution ρ ε C q B z y (ball 0 r \ {0})) :
    ∃ (r' : ℝ) (z' : Configuration E4) (y' : E4 → W) (k : E4 → SpinGaugeGroup),
      0 < r' ∧ r' ≤ r ∧ (1 : Bundle _ SpinGaugeGroup).SmoothConfigAt ⊤ z' 0 ∧ SmoothAt ⊤ y' 0 ∧
      InGauge ρ B z y k z' y' (ball 0 r' \ {0})

/-- The local regularity threshold. -/
def eps (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) : ℝ := Classical.epsilon (Estimates ρ)

end LocalCompactness

end Yamabe.Uhlenbeck

end

end

end OAI
