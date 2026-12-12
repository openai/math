module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Basic

/-!
# Relative law and Wasserstein distance (statement vocabulary)

*Arithmetic estimates* §B3; *p-adic Schanuel* variants.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
open MeasureTheory Filter Set Topology
open scoped ENNReal

open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice

/-- The call function of a probability law, at a real strike. -/
def curve (μ : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ z, (z - s)⁺ ∂μ

/-- Convex order (on laws of finite first moment).

This formulation takes all real-valued convex functions with finite expectation
against the second law. -/
def ConvexOrder (μ ν : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ConvexOn ℝ univ f → Integrable f ν →
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤ ∫ z, f z ∂ν

/-- The quadratic Wasserstein distance (on Borel probability laws of finite
second moment). Formulated as an extended nonnegative real. -/
def wasserstein {Y : Type*} [MeasurableSpace Y] [PseudoMetricSpace Y]
    (μ ν : Measure Y) : ℝ≥0∞ :=
  ⨅ ρ : Measure (Y × Y), ⨅ (_ : ρ.map Prod.fst = μ), ⨅ (_ : ρ.map Prod.snd = ν),
    (∫⁻ p, edist p.1 p.2 ^ 2 ∂ρ) ^ (1/2 : ℝ)

section
variable {X : Type*} [Lattice X] [Book X]

open Classical in
/-- The relative law as probability measure. Under `Light`, this is unambiguous. -/
def relativeP (x y : X) : ProbabilityMeasure ℝ :=
  epsilon fun μ => Integrable id (μ : Measure ℝ) ∧ curve μ = call x y

/-- The relative law in a shifted lattice with volume. -/
def relative (x y : X) : Measure ℝ := relativeP x y

instance (x y : X) : IsProbabilityMeasure (relative x y) :=
  inferInstanceAs <| IsProbabilityMeasure (relativeP x y : Measure ℝ)

/-- The relative law, values measured in units of `R`. -/
def relativeScaled (x y : X) (R : ℝ) : ProbabilityMeasure ℝ :=
  (relativeP x y).map (fun z => z / R)

end

/-- Weak (ultra)limit of relative laws. -/
def lawCut {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] [∀ i, Book (X i)]
    (u : Filter ι) (x y : ∀ i, X i) (R : ι → ℝ) : ProbabilityMeasure ℝ :=
  limUnder u (fun i => relativeScaled (x i) (y i) (R i))
