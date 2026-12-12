module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.CoupledComparison
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ComplexPoints.ExceptionAvoidance
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.System

/-!
# Coupled selections for p-adic Schanuel

A calibration problem satisfying the product-formula and comparison
hypotheses admits archimedean selections and compatible p-adic selections.
The conclusion includes control of comparison tests, phase avoidance and
compatibility with the archimedean templates.
-/

@[expose] public section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice

def CoupledSelections : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [HasFullValueGroup] (u : LocalPriceExtension p) (v : Profile),
    v.Tight → Score.Conic v →
    ∀ j : CalibrationProblem p, (∀ n, PlaceComparison.HasLocalCouplings u v (j.μ n)) →
    ∀ J : Type, ∀ [Fintype J],
      ∃ f : OAI.NumberTheory.Transcendence.Schanuel.Calibration.SelectedScales j.plan,
        f.Focus ∧ ComplexPoints.AvoidsSmallExceptions f ∧ (∀ i s, GHZ.Ready (f.env i s)) ∧
        HasCoupledSelection u j f J

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling
