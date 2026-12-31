module

public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
public import OAI.NumberTheory.Langlands.CompactURep
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Casimir eigenvalues

For compact Lie groups; nonnegative sign, using the bi-invariant metric determined
by the inner product on the Lie algebra. We define via (casimir) in P2 §48; later
files prove the identity and estimates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UDual

variable {G : Type*} [Group G] [TopologicalSpace G] (ρ : UDual G)

/-- Casimir energy identity in one orthonormal basis. -/
def IsCasimir (c : ℝ) : Prop :=
  ∀ v : ρ.Space,
    (∑ j, ‖deriv (fun t : ℝ => ρ.act (LieAlg.exp (t • stdOrthonormalBasis ℝ (LieAlg G) j)) v) 0‖^2)
      = c * ‖v‖^2

/-- Eigenvalue of the positive Laplacian on matrix coefficients of `ρ`. -/
def casimir : ℝ :=
  max 0 (Classical.epsilon ρ.IsCasimir)

lemma casimir_nonneg : 0 ≤ ρ.casimir :=
  le_max_left _ _

end OAI.NumberTheory.Langlands.UDual
