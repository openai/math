module

public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Continuation.GaugeConvergence
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Clutching.ChargeLattice

namespace OAI

@[expose] public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
open Set Filter

namespace Yamabe.Continuation.PerturbedEquations.Compactness
open Manifolds Monopole Clutching

venue X (Rn 4)

/-- Topological hypotheses for compactness and canonicalization. -/
structure ChargeHypotheses (P : Bundle X SO4) (o : Orientation X)
    (Canonical : Bundle X SpinGaugeGroup → Prop) : Prop where
  regular_bundle : P.Regular ⊤
  orient : o.Regular
  charge_mem_lattice (B : Bundle X SpinGaugeGroup) : B.Regular ⊤ → B.rotationBundle = P → chargeLattice (charge o B.adjointGaugeBundle)
  rep (B : Bundle X SpinGaugeGroup) : B.Regular ⊤ → B.rotationBundle = P → charge o B.adjointGaugeBundle ≤ target →
    ∃ (B₀ : Bundle X SpinGaugeGroup) (u : X → SpinGaugeGroup), Canonical B₀ ∧ B₀.Regular ⊤ ∧ B₀.rotationBundle = P ∧
      B.Gauge B₀ ⊤ u

/-- Convergence with controlled charge drop, strict unless full convergence. -/
def ChargeDrop {I : Type} (l : Filter I) (o : Orientation X)
    (B : I → Bundle X SpinGaugeGroup) (z : I → Configuration X) (B₀ : Bundle X SpinGaugeGroup) (z₀ : Configuration X) : Prop :=
  (∀ᶠ i in l, charge o B₀.adjointGaugeBundle ≤ charge o (B i).adjointGaugeBundle) ∧
  ∃ D : Set X, D.Finite ∧ GaugeConvergenceOff l B z B₀ z₀ D ∧
    ((∃ᶠ i in l, charge o (B i).adjointGaugeBundle = charge o B₀.adjointGaugeBundle) → D = ∅)

end Yamabe.Continuation.PerturbedEquations.Compactness

end

end OAI
