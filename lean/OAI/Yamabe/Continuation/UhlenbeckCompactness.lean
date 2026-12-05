module

public import OAI.Yamabe.Continuation.CompactnessHypotheses
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Uhlenbeck.AugmentedDefs
import OAI.Yamabe.Continuation.ChargeDrop

namespace OAI

public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
open Set Filter

namespace Yamabe.Continuation.PerturbedEquations.Compactness
open Manifolds Monopole Clutching _root_.OAI.Yamabe.Uhlenbeck

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
variable {I W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Compactness with charge drop for bounded augmented solution families. -/
theorem solution_compact {l : Ultrafilter I}
    {P : Bundle X SO4} {o : Orientation X} {Canonical : Bundle X SpinGaugeGroup → Prop}
    (h : ChargeHypotheses P o Canonical)
    {ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)} (hρ : ∀ k v, ‖ρ k v‖ = ‖v‖)
    {q : AugmentedEquation (FilterLimit l × X) W}
    (hq : q.RegularBackgroundOn (P.pull Prod.snd) ρ univ)
    (hor : ∀ p, (q.slice p).solderForm.orient = o)
    {B : I → Bundle X SpinGaugeGroup}
    (hrot : ∀ i, (B i).rotationBundle = P)
    (hk : ∀ i, charge o (B i).adjointGaugeBundle ≤ target)
    {z : I → Configuration X} {y : I → X → W}
    (hs : ∀ i, (q.slice (FilterLimit.at i)).Solves (B i) ρ (z i) (y i) univ)
    {C : ℝ} (hb : ∀ i x, ‖(z i).v x‖ ≤ C ∧ ‖y i x‖ ≤ C) :
    ∃ (B₀ : Bundle X SpinGaugeGroup) (z₀ : Configuration X) (y₀ : X → W),
      Canonical B₀ ∧ B₀.rotationBundle = P ∧ charge o B₀.adjointGaugeBundle ≤ target ∧
      (q.slice FilterLimit.limitPoint).Solves B₀ ρ z₀ y₀ univ ∧
      ChargeDrop l o B z B₀ z₀ :=
  Uhlenbeck.solution_compact (l := l) (ρ := ρ) (q := q) (B := B) (z := z) (y := y) (C := C)
    h hρ hq hor hrot hk hs hb

end Yamabe.Continuation.PerturbedEquations.Compactness

end

end OAI
