module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Monopole.SpinGauge
public import OAI.Yamabe.Manifolds.Bundle.FiberMaps

namespace OAI

/-!
# Prescriptions

A prescription is an algebraic, possibly nonlinear, map between associated bundles,
equivariant for gauge transformations and meaningful on any combined lift of
a fixed rotation bundle. A motivating example is a map taking spinor values
to self-dual curvature values.

Concretely, relative to the discontinuous coordinates of the rotation bundle,
we represent prescriptions by raw fields `f : X → V → W` and impose
`SmoothEquivariantOn` requiring gauge-equivariance and smoothness.

-/

@[expose] public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
noncomputable section

namespace Yamabe.Monopole.Prescription
open Manifolds

variable {X Y V W : Type*}
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (ρ : SpinGaugeGroup →G (V ≃L[ℝ] V)) (σ : SpinGaugeGroup →G (W ≃L[ℝ] W))

/-- Gauge equivariance. -/
def GaugeEquivariant (f : V → W) : Prop :=
  ∀ (g : GaugeGroup) (v : V), f (ρ (SpinGaugeGroup.gauge g) v) = σ (SpinGaugeGroup.gauge g) (f v)

/-- Rotation action, via a fixed section of the combined group.
For gauge-equivariant functions the result does not depend on that choice,
cf. `GaugeEquivariant.rotate_apply`. -/
def rotate (a : SO4) (f : V → W) : V → W :=
  fun v => σ (SpinGaugeGroup.split a) (f ((ρ (SpinGaugeGroup.split a)).symm v))

/-- Pull a prescription along a map of bases with bundle isomorphism.
Convention: a is the isomorphism **from** the pulled bundle **to** the new bundle. -/
def pull (φ : X → Y) (a : X → SO4) (f : Y → V → W) : X → V → W :=
  fun x => rotate ρ σ (a x) (f (φ x))

variable [TopologicalSpace X] [Space X]

/-- Prescription validity and smoothness on a subset. -/
structure SmoothEquivariantOn (P : Bundle X SO4) (ρ : SpinGaugeGroup →G (V ≃L[ℝ] V))
    (σ : SpinGaugeGroup →G (W ≃L[ℝ] W))
    (f : X → V → W) (s : Set X) : Prop where
  eqv : ∀ x ∈ s, GaugeEquivariant ρ σ (f x)
  smooth : ((P.push SpinGaugeGroup.split).push ρ).SmoothFiberMapOn ((P.push SpinGaugeGroup.split).push σ) ⊤ f s

end Yamabe.Monopole.Prescription

end

end

end OAI
