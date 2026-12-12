module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SymmetricFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SphereDegree

/-!
# A predicate for actual orientation dependence

For *Arithmetic estimates* §C.1; also actual alternation (energy reduction), *p-adic Schanuel* L7967.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

open scoped ComplexConjugate

universe u

abbrev Globe := OnePoint ℂ

/-- Conjugation (orientation reversal) on the Riemann sphere. -/
def polar (x : Globe) : Globe := x.elim .infty (fun z => ↑(conj z))

variable {X : Type u} [MetricSpace X]

/-- Total ordinary Dirichlet energy of a field on the Riemann sphere. -/
def powerTotal (f : Globe → X) : ℝ≥0∞ :=
  paste (dirichlet 1) id f univ

/-- A bubble based at `c`: Lipschitz field, constant off a disk. -/
def ReversalWitness (c : X) (f : Globe → X) : Prop :=
  Lip f ∧ EqOn f (fun _ => c) (Sail.land '' (closedBall 0 3))ᶜ

variable [WSpace X] [Space X]

/-- This target (or specified subspace) admits strict alternating cost reduction and bona fide
asymmetric energies on a closed surface — in fact on a bubble based at `c`. -/
def OrientationSensitive (c : X) (s : Set X := univ) : Prop :=
  ∃ f : Globe → X, ReversalWitness c f ∧ (∀ x, f x ∈ s) ∧ Lip (f ∘ polar) ∧
    cost f < powerTotal f ∧ powerTotal f < cost (f ∘ polar) ∧ cost (f ∘ polar) ≠ ⊤

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
