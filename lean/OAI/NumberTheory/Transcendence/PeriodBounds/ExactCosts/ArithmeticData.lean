module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.RationalSupport
public import OAI.NumberTheory.Transcendence.PeriodBounds.EmbeddingLaw.UniformMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
## Bridge-ready arithmetic data

The coefficients live in K, a number field or algebraic extension.
Always retain infinity; optionally retain finite rational places too.
At retained places use prices over the completed algebraic closure,
drawn conditionally on the embedding (both orientations at infinity).
Elsewhere use only mean log-norms.

Measurable space instances: `open scoped EmbeddingLaw ExactCosts`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts

open Tensor Tensor.Flat Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open MeasureTheory Arith TopologicalSpace
attribute [local instance] Arith.primes_fact
open ProbabilityTheory EmbeddingLaw

def dyadic : RPlace := some ⟨2, Nat.prime_two⟩

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

variable (K) in
def subq : K →+* qbar :=
  (IsAlgClosed.lift (R := ℚ)).toRingHom

variable (K) in
/-- Haar probability on embeddings. -/
def sky (v : RPlace) : Measure (K →+* completedAt v) :=
  (shower (completedAt v)).map (fun σ => σ.comp (subq K))

instance (v : RPlace) : IsProbabilityMeasure (sky K v) :=
  by unfold sky; infer_instance

def tailFee {X : Type} [Fintype X] (v : RPlace) (x : X → K) : ℝ :=
  ∫ σ, Real.log (size v (σ ∘ x)) ∂(sky K v)

/-- Local data on a set of rational places containing infinity. -/
structure Sheet (B : ConicProfile K) (s : Set RPlace) (t : ℝ) where
  arch : none ∈ s
  law (v : RPlace) (hv : v ∈ s) : Kernel (K →+* completedAt v) (Warm v t)
  [markov (v : RPlace) (hv : v ∈ s) : IsMarkovKernel (law v hv)]
  kind (v : RPlace) (hv : v ∈ s) (σ) : Kind B v t σ (law v hv σ)
  mirror (σ) : (law none arch σ).map Thermal.conjugate = law none arch (mirror σ)

attribute [instance] Sheet.markov

namespace Sheet

variable {B : ConicProfile K} {s : Set RPlace} {t : ℝ} (D : Sheet B s t)

def joint (v : RPlace) (hv : v ∈ s) : Measure ((K →+* completedAt v) × Warm v t) :=
  sky K v ⊗ₘ D.law v hv

instance (v : RPlace) (hv : v ∈ s) : IsProbabilityMeasure (D.joint v hv) := by
  unfold joint
  infer_instance

def mean (v : RPlace) (hv : v ∈ s) {X : Type} [Finite X] [Nonempty X]
    (L : Layout Plane X) (x : X → K) :=
  ∫ z, z.2.log L (z.1 ∘ x) ∂(D.joint v hv)

/-- Charge expected costs at the places in S; allow a summable upper bound
for the expected log-norm outside S. -/
def Bridge : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X]
    (L N : Layout Plane X) (x : X → K) (_hx : x ≠ 0)
    (g : ℝ) (d : ℕ), 0 < g → 0 < d → Spread L N g d →
    ∀ (S : Finset RPlace) (hS : ↑S ⊆ s), none ∈ S →
    ∀ (b : RPlace → ℝ), Summable b → (∀ v, (if v ∈ S then 0 else tailFee v x) ≤ b v) →
    t/2 * Real.log d - (insert dyadic S).card * B.margin L N x g d -
        Real.log 2 / (2*g) * t^2 * Real.log d ≤
      (∑ v ∈ S.attach, (D.mean v (hS v.2) L x - B.log L x)) + t * ∑' v, b v

end Sheet

variable (K) in
/-- Bridge-ready arithmetic laws for all charges. -/
structure Roof (s : Set RPlace) where
  bench : ConicProfile K
  sheet (t : ℝ) (ht : 0 < t) : Sheet bench s t
  bridge (t : ℝ) (ht : 0 < t) : (sheet t ht).Bridge

end OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts
