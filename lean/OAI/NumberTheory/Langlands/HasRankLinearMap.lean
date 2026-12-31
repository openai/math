module

public import OAI.NumberTheory.Langlands.HasRank
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import OAI.NumberTheory.Langlands.FiniteProjective.LinearMap
import OAI.NumberTheory.Langlands.IsBCLinearMap
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Rank of linear maps
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped TensorProduct

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

lemma FiniteProjective.rankAtStalk_linearMap
    (h : FiniteProjective R M) (h' : FiniteProjective R N) (p : PrimeSpectrum R) :
    Module.rankAtStalk (M →ₗ[R] N) p = Module.rankAtStalk M p * Module.rankAtStalk N p := by
  have := h.finite
  have := h.projective
  have := h'.finite
  have := h'.projective
  have := (h.linearMap h').finite
  have := (h.linearMap h').projective
  rw [Module.rankAtStalk_eq, Module.rankAtStalk_eq, Module.rankAtStalk_eq]
  let K := p.asIdeal.ResidueField
  change Module.finrank K (K ⊗[R] (M →ₗ[R] N)) =
    Module.finrank K (K ⊗[R] M) * Module.finrank K (K ⊗[R] N)
  rw [((isBC_extendSL R K M).linearMap (isBC_extendSL R K N) h).fromTensor.finrank_eq,
    Module.finrank_linearMap]

lemma HasRank.linearMap {m n : ℕ} (h : HasRank R M m) (h' : HasRank R N n) :
    HasRank R (M →ₗ[R] N) (m * n) where
  toFiniteProjective := h.toFiniteProjective.linearMap h'.toFiniteProjective
  rank p := by
    rw [h.toFiniteProjective.rankAtStalk_linearMap h'.toFiniteProjective,
      h.rank p, h'.rank p]

lemma HasRank.dual {n : ℕ} (h : HasRank R M n) : HasRank R (M →ₗ[R] R) n := by
  simpa using h.linearMap (HasRank.self R)

end OAI.NumberTheory.Langlands
