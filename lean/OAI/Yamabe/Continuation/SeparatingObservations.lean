module

public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Gauge.ConfigurationAction
public import OAI.Yamabe.Continuation.GaugeConvergence

namespace OAI

/-!
# Gauge-invariant observations

Countably many real-valued functions separate smooth gauge classes. They
respect smooth convergence modulo gauge outside a finite set.
-/

@[expose] public section

namespace Yamabe.Continuation.PerturbedEquations.Observations

open Manifolds Monopole Sobolev Gauge
open Filter Topology

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]

/-- Countably many real-valued observations on configurations.
They are gauge-invariant, separate smooth classes (when testing a bundle in `S`),
and pass to limits in smooth gauge convergence off a finite set. -/
structure SeparatingFamily (Q : Bundle X SO4) (S : Set (Bundle X SpinGaugeGroup)) (m : ℕ)
    [HighOrder m] where
  values : Bundle X SpinGaugeGroup → Configuration X → ℕ → ℝ
  continuous {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)] (hr : B.rotationBundle = Q) :
    Continuous (fun x : ConfigurationSpace B (m + 1) => values B (configuration x))
  invariant {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)] (hr : B.rotationBundle = Q)
      (g : SobolevGaugeGroup B (m + 2)) (x : ConfigurationSpace B (m + 1)) :
    values B (configuration ((configurationAction B (m + 1)).act g x)) = values B (configuration x)
  separates {B C : Bundle X SpinGaugeGroup} {u v : Configuration X}
      (hB : B.Regular ⊤) (hC : C.Regular ⊤) (hr : B.rotationBundle = Q) (hr' : C.rotationBundle = Q)
      (hu : B.SmoothConfig ⊤ u) (hv : C.SmoothConfig ⊤ v)
      (hS : B ∈ S) (he : values B u = values C v) :
    ∃ g, B.Gauge C ⊤ g ∧ B.act C g u = v
  tendsto {I : Type} {l : Filter I}
      {B : I → Bundle X SpinGaugeGroup} {u : I → Configuration X}
      {B₀ : Bundle X SpinGaugeGroup} {u₀ : Configuration X} {D : Set X}
      (hB : ∀ i, (B i).Regular ⊤) (hr : ∀ i, (B i).rotationBundle = Q) (hu : ∀ i, (B i).SmoothConfig ⊤ (u i))
      (hB₀ : B₀.Regular ⊤) (hr₀ : B₀.rotationBundle = Q) (hu₀ : B₀.SmoothConfig ⊤ u₀)
      (hD : D.Finite) (h : Compactness.GaugeConvergenceOff l B u B₀ u₀ D) :
    Tendsto (fun i => values (B i) (u i)) l (𝓝 (values B₀ u₀))

end Yamabe.Continuation.PerturbedEquations.Observations

end

end OAI
