module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.Prices
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.LocalPrices

/-!
## Samples at one column

Given a place embedding σ, the local price is sampled on `Piece σ t`.
This lives on completed coefficients at infinity; on the stage field
itself at finite places.

FACTORED OUT of Sample.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison

open ExactCosts Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open ProbabilityTheory Arith MeasureTheory Filter Topology
attribute [local instance] Arith.primes_fact

namespace Sample

variable {K : Type} [Field K] [NumberField K] {b : ConicProfile K} {t : ℝ}
variable {X : Type} [Finite X] [Nonempty X]
variable {v : RPlace}

-- Stage samples and stage expectation
abbrev Piece (σ : K →+* completedAt v) (t : ℝ) : Type 1 :=
  match v with
  | none => Thermal t
  | some p => letI := coldNorm p σ; OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice K t

section
variable (σ : K →+* completedAt v)

scoped instance : TopologicalSpace (Piece σ t) := by cases v <;> infer_instance
scoped instance : MeasurableSpace (Piece σ t) := borel _
scoped instance : BorelSpace (Piece σ t) := ⟨rfl⟩
scoped instance : CompactSpace (Piece σ t) := by cases v <;> infer_instance

def shift (z : Plane) : C(Piece σ t, Piece σ t) :=
  match v with
  | none => ⟨_, Warm.continuous_translate (v := none) z⟩
  | some p =>
      letI := coldNorm p σ
      ⟨_, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_translate z⟩

end

variable (K) in
abbrev Drop (v : RPlace) (t : ℝ) :=
  Σ σ : K →+* completedAt v, Piece σ t

def trial (L : Layout Plane X) (x : X → K) : C(Drop K v t, ℝ) :=
  match v with
  | none => ⟨fun d => Thermal.log d.2 L (d.1 ∘ x),
      continuous_sigma_iff.mpr fun τ => Thermal.continuous_log t L (τ ∘ x)⟩
  | some p => ⟨fun d => letI := coldNorm p d.1; OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.log d.2 L x,
      continuous_sigma_iff.mpr fun τ =>
        letI := coldNorm p τ; OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_log ..⟩

variable (D : Portion b t)

def law (τ : K →+* completedAt v) : Measure (Piece τ t) :=
  match v with
  | none => D.law τ
  | some p => letI := coldNorm p τ; (D.finiteAt p τ).law

variable (σ : K →+* completedAt v)

scoped instance : IsProbabilityMeasure (law D σ) := by
  cases v
  · exact D.prob σ
  · rename_i p
    let := coldNorm p σ
    exact (D.finiteAt p σ).prob

end Sample

end OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison
