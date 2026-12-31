module

public import OAI.NumberTheory.Langlands.Imprint
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Stage

/-!
# Sector labels in a narrow aperture

Near a typical label, a small offset chart modulo the compact
stabilizer is injective. This produces sectors where displacement
sweeps a target of nearly the nominal mass, with inner and outer
approximations independent of the base label within each sector.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Set MulOpposite

namespace Plaque.Geo

variable {J D H : Type} [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
  [Group J] [MulAction Jᵐᵒᵖ D] [Nonempty D]

structure Fan (G : Geo J D H) (K : Subgroup J) (Ω : Jordan G.ν) (ε η : ℝ) where
  n : ℕ
  V : Fin n → Set D
  X : Fin n → Set D
  Y : Fin n → Set D
  smallV i : V i ∈ G.plaques.small
  smallX i : X i ∈ G.plaques.small
  smallY i : Y i ∈ G.plaques.small
  fixedV i : Plaques.Fixed K (V i)
  fixedX i : Plaques.Fixed K (X i)
  fixedY i : Plaques.Fixed K (Y i)
  sub i : X i ⊆ Y i
  apart : Pairwise (Function.onFun Disjoint V)
  loss : G.plaques.μ (⋃ i, V i)ᶜ ≤ η
  lower i : G.ν.real Ω - ε ≤ G.plaques.μ (X i) / G.vol.real K
  upper i : G.plaques.μ (Y i) / G.vol.real K ≤ G.ν.real Ω + ε
  inner {i d e} : d ∈ V i → e ∈ X i → ∃ g ∈ Ω, ∃ j ∈ K, G.Blur (op j • G.shift d g) e
  outer {i d g} : d ∈ V i → g ∈ Ω → G.shift d g ∈ Y i

end Plaque.Geo

namespace LatticeModifications

open scoped Matrix.Norms.Operator

class HaveFans : Prop where
  fans {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      (l : S.Scope p) :
    letI := (l.setting Unit).action
    ∃ γ > (0 : ℝ), ∀ K₀ : Subgroup (Unit → l.J), IsCompact (K₀ : Set (Unit → l.J)) →
      ∃ C > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ Ω : Jordan (Offset.Haar S.n F S.b),
        (∀ g ∈ Ω, ∀ h ∈ Ω, ‖(S.offsetW (g*h⁻¹)).val - 1‖ ≤ δ) →
        ∀ ε > 0, ∀ K : Subgroup (Unit → l.J), IsOpen (K : Set (Unit → l.J)) → K ≤ K₀ →
          Nonempty ((l.geometry.pi Unit).Fan K Ω.functionUnit ε (C * δ ^ γ))

end LatticeModifications
end OAI.NumberTheory.Langlands
