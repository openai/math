module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Units of the Kontsevich–Zagier ring (Paper 1 prop:A-degree, units conclusion)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ

open Set Filter Topology


/-- Units of the KZ ring are exactly nonzero algebraic numbers.
And π is a period but 1/π is not. -/
def UnitsResult : Prop :=
  (∀ z : periodRing, IsUnit z ↔ (z : ℂ) ∈ qbar ∧ z ≠ 0) ∧
  (Real.pi : ℂ) ∈ periodRing ∧ (Real.pi : ℂ)⁻¹ ∉ periodRing

/-- Input to the Γ-extension: period ring admits a degree (on multiplication),
nonnegative integral on nonzero elements and assigning degree 1 to π. -/
def PiCost : Prop :=
  ∃ d : ℂ → ℕ,
    (∀ x ∈ periodRing, ∀ y ∈ periodRing, x * y ≠ 0 → d (x * y) = d x + d y) ∧
    d Real.pi = 1

/-- π has a KZ presentation. -/
def PiPeriod : Prop := (Real.pi : ℂ) ∈ periodRing

end OAI.NumberTheory.Transcendence.KZ
