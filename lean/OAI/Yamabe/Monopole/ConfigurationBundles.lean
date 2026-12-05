module
public import OAI.Yamabe.Manifolds.Bundle.Combined
public import OAI.Yamabe.Monopole.ConfigurationFiber
public import OAI.Yamabe.Monopole.SpinGaugeLie
public import OAI.Yamabe.Monopole.SpinGaugeDuality
public import OAI.Yamabe.Monopole.ChiralAction
public import OAI.Yamabe.Manifolds.SmoothGroupHom.Representation
public import OAI.Yamabe.Manifolds.BundleTangent

namespace OAI

/-! # Bundles associated to a combined structure -/

@[expose] public section
noncomputable section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Monopole
open Yamabe.Manifolds

/-- Combined-group representation on the equation output. -/
def SpinGaugeGroup.out : SpinGaugeGroup →G (EquationFiber ≃L[ℝ] EquationFiber) :=
  SpinGaugeGroup.selfDual.prodGL SpinGaugeGroup.neg

theorem SpinGaugeGroup.out_apply (k : SpinGaugeGroup) (w : EquationFiber) :
    SpinGaugeGroup.out k w = (SpinGaugeGroup.selfDual k w.1, SpinGaugeGroup.neg k w.2) := rfl

end Yamabe.Monopole

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole
variable {X : Type}

/-- Gauge Lie algebra bundle, the adjoint of `B.adj`. -/
def gaugeAlgebraBundle (B : Bundle X SpinGaugeGroup) : VectorBundle X Monopole.GaugeAlgebra :=
    B.push SpinGaugeGroup.adGauge

/-- Positive spinors. -/
def positiveSpinors (B : Bundle X SpinGaugeGroup) : VectorBundle X Spinor := B.push SpinGaugeGroup.pos

/-- Negative spinors. -/
def negativeSpinors (B : Bundle X SpinGaugeGroup) : VectorBundle X Spinor := B.push SpinGaugeGroup.neg

/-- Self-dual components with values in `B.gaugeAlgebraBundle`. -/
def selfDualForms (B : Bundle X SpinGaugeGroup) : VectorBundle X
    (DualityComponents Monopole.GaugeAlgebra) := B.push SpinGaugeGroup.selfDual

/-- Anti-self-dual components with values in `B.gaugeAlgebraBundle`. -/
def antiSelfDualForms (B : Bundle X SpinGaugeGroup) : VectorBundle X
    (DualityComponents Monopole.GaugeAlgebra) := B.push SpinGaugeGroup.antiSelfDual

/-- Equation output. -/
def equationTarget (B : Bundle X SpinGaugeGroup) : VectorBundle X EquationFiber :=
    B.selfDualForms.sum B.negativeSpinors

section
variable (B : Bundle X SpinGaugeGroup) (x y : X)

theorem equationTarget_eq_push : B.equationTarget = B.push SpinGaugeGroup.out := rfl

@[simp] theorem frame_gaugeAlgebraBundle : B.gaugeAlgebraBundle.frame x y = SpinGaugeGroup.adGauge (B.frame x y) := rfl
@[simp] theorem frame_positiveSpinors : B.positiveSpinors.frame x y = SpinGaugeGroup.pos (B.frame x y) := rfl
@[simp] theorem frame_negativeSpinors : B.negativeSpinors.frame x y = SpinGaugeGroup.neg (B.frame x y) := rfl
@[simp] theorem frame_selfDualForms : B.selfDualForms.frame x y = SpinGaugeGroup.selfDual (B.frame x y) := rfl
@[simp] theorem frame_antiSelfDualForms : B.antiSelfDualForms.frame x y = SpinGaugeGroup.antiSelfDual (B.frame x y) := rfl
@[simp] theorem frame_equationTarget : B.equationTarget.frame x y = SpinGaugeGroup.out (B.frame x y) := rfl

end

variable [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bundle of configuration differences. -/
def configDifferences (B : Bundle X SpinGaugeGroup) : VectorBundle X (ConfigurationFiber X) :=
  ((tangentBundle X).hom B.gaugeAlgebraBundle).sum B.positiveSpinors

end Yamabe.Manifolds.Bundle

end

end

end OAI
