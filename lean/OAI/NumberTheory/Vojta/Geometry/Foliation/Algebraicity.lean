module

public import OAI.NumberTheory.Vojta.Geometry.Slope.AdelicMetric
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Foliation algebraicity and slope transfer

This is an elementary Wronskian implementation of the slope step
of [CV]. Here `T` means the vector space of derivations.
It replaces sheaf slope theory by vector space slope theory.
-/

@[expose] public section

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]

/-- Strict seminorm in the sense of approximability by the value group.
Implies positivity on nonzero vectors (not to be confused with `Nondegenerate`). -/
def UltrametricSeminorm.Strict {v : AbsoluteValue K ℝ} {E : Type} [AddCommGroup E] [Module K E]
    (p : UltrametricSeminorm v E) : Prop :=
  ∀ x, x ≠ 0 → ∀ c : ℝ, 1 < c → ∃ a : K, p x ≤ v a ∧ v a < c * p x

/-- Transfer from the top degree bounds along algebraically independent tuples
to nonnegativity of all tangent quotient slopes.
A mild regularity hypothesis on the metric: local unit derivations preserve
the valuation ring and are closed under Lie bracket. -/
def Foliation.Transfer : Prop :=
  ∀ (k K V : Type) [Field k] [Field K] [Algebra k K] [CharZero K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (m : AdelicMetric G (Derivation k K K)),
    m.Good →
    (∀ᵐ v ∂G.μ, (m v).Strict ∧
      (∀ D, m v D ≤ 1 → ∀ x, G.abs v x ≤ 1 → G.abs v (D x) ≤ 1) ∧
      (∀ D E, m v D ≤ 1 → m v E ≤ 1 → m v ⁅D, E⁆ ≤ 1)) →

    (∀ (I : Type) [Fintype I] (x : I → K), AlgebraicIndependent k x →
      ∀ S : Submodule K (Derivation k K K),
        (∀ D : Derivation k K K, D ∈ S ↔ ∀ i, D (x i) = 0) →
        (m.sub S).deg ≤ m.deg) →
    m.MinGE 0

end OAI.NumberTheory.Vojta.Geometry
