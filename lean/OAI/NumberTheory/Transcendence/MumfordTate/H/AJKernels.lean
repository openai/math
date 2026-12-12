module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSpace

/-!
# Statements on comparison of Abel–Jacobi kernels

Predicates for use in P1 thm:H-AJ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
open scoped TensorProduct

variable {C : Type} [AddCommGroup C]

/-- Scalar extension on a submodule is injective. -/
def FlatInj (S : Type) [CommRing S] {R : Type} [CommRing R] [Algebra R S]
    {M : Type} [AddCommGroup M] [Module R M] (K : Submodule R M) : Prop :=
  Function.Injective (K.subtype.baseChange S)

/-- Consequences for the quotient and for its rationalization. -/
structure QuotientClaims (K : Submodule ℤ C) : Prop where
  finite : Module.Finite ℤ (C ⧸ K)
  flatQ : FlatInj ℚ K
  finiteQ : Module.Finite ℚ ((ℚ ⊗[ℤ] C) ⧸ K.baseChange ℚ)

/-- Archimedean claims. `f` is AJ; `f.baseChange ℚ` is rational AJ. -/
structure ArchClaims {J : Type} [AddCommGroup J] (K : Submodule ℤ C)
    (f : C →ₗ[ℤ] J) : Prop where
  ker : f.ker = K
  finite : Module.Finite ℤ f.range
  kerQ : (f.baseChange ℚ).ker = K.baseChange ℚ
  finiteQ : Module.Finite ℚ (f.baseChange ℚ).range
  dimension :
    Module.finrank ℚ (f.baseChange ℚ).range =
      Module.finrank ℚ ((ℚ ⊗[ℤ] C) ⧸ K.baseChange ℚ)

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {p : Nat.Primes}

/-- Rational ℓ-adic AJ: extend by ℚ_p-linearity from the composite
of integral AJ and the natural coefficient change. -/
def EtSpace.rational (B : EtSpace Γ p) (g : C →ₗ[ℤ] B.H1) :
    ℚ_[p] ⊗[ℚ] (ℚ ⊗[ℤ] C) →ₗ[ℚ_[p]] B.H1Q :=
  ((B.toH1Q.restrictScalars ℤ ∘ₗ g).liftBaseChange ℚ).liftBaseChange ℚ_[p]

/-- Étale kernel identities and common image dimension. -/
structure EtSpace.Claims (B : EtSpace Γ p) (K : Submodule ℤ C)
    (g : C →ₗ[ℤ] B.H1) : Prop where
  flat : FlatInj ℤ_[p] K
  ker : (g.liftBaseChange ℤ_[p]).ker = K.baseChange ℤ_[p]
  flatQ : FlatInj ℚ_[p] (K.baseChange ℚ)
  kerQ : (B.rational g).ker = (K.baseChange ℚ).baseChange ℚ_[p]
  finiteQ : Module.Finite ℚ_[p] (B.rational g).range
  dimension :
    Module.finrank ℚ_[p] (B.rational g).range =
      Module.finrank ℚ ((ℚ ⊗[ℤ] C) ⧸ K.baseChange ℚ)

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
