module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Component

/-!
# ShiftedLattice criteria at a common scale (statement vocabulary)

Raw gains in a height group (in applications, total call at the
chosen scale). With finite real ultralimits we speak of their
integrals; even in general we can take standard parts into the
extended nonnegative reals then integrate. "Total" here means
dividing all totals by the same dimension scale, rather than
by possibly different output dimensions.

Also a specification of relative law for pairs at natural scale,
including pairs outside the origin component.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice
open scoped ENNReal

variable {H : Type*} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] [HeightGroup H]
variable {X : Type*} [Lattice X] [Ledger X H]

/-- Extended standard part clamped from below by 0. -/
def amount (h : H) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : liftH s ≤ h), ENNReal.ofReal s

def extendedIntegral (x y : X) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioi 0, amount (call x y s)

/-- At natural scale, this is the extended squared distance. -/
def extendedSquared (x y : X) : ℝ≥0∞ :=
  2 * (extendedIntegral x y + extendedIntegral y x)

def Settles (x y : X) : Prop :=
  ∃ f : ℝ → ℝ, (∀ s, call x y s = liftH (f s)) ∧ Tendsto f atTop (𝓝 0) ∧
    IntegrableOn f (Set.Ioi 0)

/-- Pair criterion for being in the same component when volumes use
the natural scale: finite volume difference; finite calls with
decay and positive-axis integrability. -/
def Criterion (x y : X) : Prop :=
  (∃ s, vol y - vol x = liftH s) ∧ Settles x y ∧ Settles y x

/-- Relative-law condition. Requires integrability of each tested payoff. -/
def HasRelative (x y : X) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ s : ℝ, Integrable (fun z => (z-s)⁺) μ) ∧
    ∀ s, call x y s = liftH (curve μ s)

end OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
