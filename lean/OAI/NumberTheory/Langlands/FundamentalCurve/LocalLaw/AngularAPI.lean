module

public import OAI.NumberTheory.Langlands.UDiff
public import OAI.NumberTheory.Langlands.SU2Basic
public import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Rigidity of angular equations (statements)

This is the purely Lie-theoretic endgame in P2,
§§U12.4, U13 and U15.4.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open scoped RealInnerProductSpace
open Module

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `J` is a tuple of skew operators indexed by a basis of the Lie algebra,
presented as a linear map so we can change basis. `bracket` is
`fc:localu:eq31`. -/
structure Angular (J : LieAlg G →ₗ[ℝ] (V →L[ℝ] V)) : Prop where
  skew (x v w) : ⟪J x v, w⟫ = - ⟪v, J x w⟫
  bracket {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (LieAlg G)) (x) :
    (2 : ℝ) • J x = ∑ i, ∑ j, ⟪x, ⁅b i, b j⁆⟫ • (J (b i) * J (b j))

/-- The diagonal angular identity (`fc:localu:eq30`) on a representation
type, with prescribed exponent. -/
def SquareLaw (J : LieAlg G →ₗ[ℝ] (V →L[ℝ] V)) (ρ : UDual G) (d : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (LieAlg G)) (v : V),
    ∑ i, ∑ j, ⟪J (b i) v, J (b j) v⟫ • (ρ.diff (b i) * ρ.diff (b j)) =
      (-(d*(d+1)) * ‖v‖^2) • 1

/-- Rigidity if the angular equations hold for every type, with
positive exponents except for the trivial type. -/
def AngularFinite : Prop :=
  ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsCompactLie G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
    (J : LieAlg G →ₗ[ℝ] (V →L[ℝ] V)) (d : UDual G → ℝ),
    Angular J → (∀ ρ, SquareLaw J ρ (d ρ)) → (∀ ρ, 0 ≤ d ρ) →
    (∀ (ρ : UDual G), (∃ g, ρ.ρ g ≠ 1) → 0 < d ρ) →
    (∃ σ : SU2 →ₜ* G, Function.Surjective σ) ∧
    (∀ ρ, d ρ = (ρ.dim - 1 : ℝ)/2)

/-- Rigidity for a simple algebra admitting a codimension-two subalgebra,
if we have a Clifford relation on the adjoint orbit of one nonzero vector.
Does not need `SquareLaw` on every type. -/
def AngularReal : Prop :=
  ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsCompactLie G] [ConnectedSpace G]
    [LieAlgebra.IsSimple ℝ (LieAlg G)]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
    (J : LieAlg G →ₗ[ℝ] (V →L[ℝ] V)),
    Angular J →
    (∃ H : LieSubalgebra ℝ (LieAlg G), finrank ℝ H + 2 = finrank ℝ (LieAlg G)) →
    (∃ (x : LieAlg G) (c : ℝ), x ≠ 0 ∧ 0 < c ∧ ∀ g : G,
      J (LieAlg.Ad g x) * J (LieAlg.Ad g x) = (-c) • 1) →
    (∃ σ : SU2 →ₜ* G, Function.Surjective σ) ∧
    (∀ ρ d, 0 ≤ d → SquareLaw J ρ d → d = (ρ.dim - 1 : ℝ)/2)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
