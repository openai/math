module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Envelope

/-!
## What the label test forces

*Arithmetic estimates* §A.8 lines 3061–82 (and “force the sharp direct sum
rule” at line 2940). While this might be read just as a proof technique
for Theorem A.1, we include this hedge. The statements in `Forcing`
show this for *any* probabilities on admissible prices.

* Given the label (binary) inequality in expectation on some
  site subset, the cap on labels there (all alphabets) is saturated
  on support.
* If the label inequality holds for all nonempty subsets, the
  direct sum rule holds throughout support.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical Matrix Kronecker

variable {K : Type} [Field K]
variable {I X Y Z : Type}

open MeasureTheory

variable [NumberField K]

abbrev Ad (B : ConicProfile K) (v : Place K) (t : ℝ) (s : Finset Plane) :=
  {p // Admissible B v t s p}

/-- The label inequality in expectation on one binary label. -/
def Test (B : ConicProfile K) (t : ℝ) (s : Finset Plane)
    (μ : (v : Place K) → Measure (Ad B v t s)) (u : Finset Plane) : Prop :=
  let L := sh u (Fin 2)
  let x := shared u (Fin 2) K
  t / 2 * Real.log 2 ≤ ∑' v : Place K,
    v.weight * ((∫ p, Real.log (p.val.ρ L x) ∂(μ v)) - B.log L x)

def AtCap (B : ConicProfile K) (v : Place K) (t : ℝ) (u : Finset Plane)
    (p : Slip K) : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I],
    p.ρ (sh u I) (shared _ _ K) = cap B v t (sh u I) (shared _ _ K)

def Forcing : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (B : ConicProfile K) {t : ℝ} (_ht : 0 < t) (s : Finset Plane)
    (μ : (v : Place K) → Measure (Ad B v t s)) [∀ v, IsProbabilityMeasure (μ v)],
  (∀ (v : Place K) {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X),
    L.supp ⊆ s → ∀ x,
      Integrable (fun p => Real.log (p.val.ρ L x)) (μ v)) ∧
  ∀ (v : Place K), ∀ p ∈ (μ v).support,
    (∀ u ⊆ s, u.Nonempty → Test B t s μ u → AtCap B v t u p.val) ∧
    ((∀ u ⊆ s, u.Nonempty → Test B t s μ u) → Direct v t s p.val)

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
