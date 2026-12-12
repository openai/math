module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Basic

/-!
# Forms, degree and dual line: statement vocabulary
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- dh, coefficients pointwise in preferred chart differential. -/
def dh (h : S → ℂ) : S → ℂ := fun x =>
  deriv (h ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

/-- Pointwise covectors (complex coefficients in preferred chart differential)
forming a holomorphic 1-form. -/
def OneForm (f : S → ℂ) : Prop :=
  ∀ (h : S → ℂ) (x : S), Coord h x → HolAt (f / dh h) x

/-- Genus defined by dimension of holomorphic 1-forms. -/
def Genus (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] (g : ℕ) : Prop :=
  ∃ W : Submodule ℂ (S → ℂ),
    (∀ f, f ∈ W ↔ OneForm f) ∧ FiniteDimensional ℂ W ∧ Module.finrank ℂ W = g

namespace Line

/-- Degree n, given by exhibiting L = O(D) for a divisor of degree n:
exhibit a meromorphic section with divisor D, i.e., locally a
holomorphic frame times a coordinate power with exponent D(x). -/
def HasDegree (L : Line S) (n : ℤ) : Prop :=
  ∃ (D : S → ℤ), (Function.support D).Finite ∧ ∑ᶠ x, D x = n ∧
  ∃ (s : S → ℂ), ∀ x, ∃ u h : S → ℂ, L.Frame u x ∧ Coord h x ∧
    ∀ᶠ y in 𝓝 x, s y = u y * (h y - h x) ^ D x

/-- Identify M as the K-dual to L (Serre dual), using the preferred
basis also to trivialize M = K ⊗ L⁻¹ pointwise. -/
def Dual (L M : Line S) : Prop :=
  ∀ (u h : S → ℂ) (x : S), L.Frame u x → Coord h x → M.Frame (dh h / u) x

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
