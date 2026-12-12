module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.ConnectionProperties

/-!
# Divisorial regularity of algebraic connections

The test includes divisors over all finitely generated extensions with a
complex embedding of the coefficient field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix

/-- Test regularity even on arbitrary divisors, even after extending
the base field. -/
def HasDivisorialRegularity (E A : Type) [CommRing E] [CommRing A] [Algebra E A]
    {n : Type} [Fintype n] (ω : Matrix n n Ω[A⁄E]) : Prop :=
  ∀ (k O K : Type) [Field k] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra k O] [Algebra k K] [Algebra O K] [IsFractionRing O K]
    [IsScalarTower k O K] [Algebra.EssFiniteType k O]
    [Algebra E k] [Algebra E K] [Algebra A K] [IsScalarTower E k K] [IsScalarTower E A K]
    (_ : k →+* ℂ),
    let π := algebraMap O K
    let m := IsLocalRing.maximalIdeal O
    (∀ t, Irreducible t → ∃ d : Derivation k K K,
      d (π t) = 1 ∧ ∀ a, d (π a) ∈ Set.range π) ∧
    ∃ M : Submodule O (n → K), M.IsLattice K ∧
      ∀ (d : Derivation k K K), (∀ a, d (π a) ∈ Set.range π) →
        (∀ a ∈ m, d (π a) ∈ π '' (m : Set O)) →
        Set.MapsTo (pullbackConnection ω (d.restrictScalars E)) M M

end OAI.NumberTheory.Transcendence.IteratedPeriods
