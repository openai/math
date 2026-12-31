module

public import OAI.NumberTheory.Langlands.HasRank
public import OAI.NumberTheory.Langlands.FiniteProjective.AlgebraBasic

/-!
# Finite projective modules of constant rank
-/

public section

namespace OAI.NumberTheory.Langlands.HasRank

open TensorProduct

variable {R M N : Type} [CommRing R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {m n : ℕ}

lemma equiv (h : HasRank R M m) (e : M ≃ₗ[R] N) : HasRank R N m :=
  ⟨h.toFiniteProjective.equiv e, by rw [← Module.rankAtStalk_eq_of_equiv e]; exact h.rank⟩

lemma prod (h : HasRank R M m) (h' : HasRank R N n) :
    HasRank R (M × N) (m + n) := by
  refine ⟨h.toFiniteProjective.prod h'.toFiniteProjective, ?_⟩
  have := h.finite
  have := h.projective
  have := h'.finite
  have := h'.projective
  simp [Module.rankAtStalk_prod, h.rank, h'.rank]

lemma tensor (h : HasRank R M m) (h' : HasRank R N n) :
    HasRank R (M ⊗[R] N) (m * n) := by
  refine ⟨h.toFiniteProjective.tensor h'.toFiniteProjective, ?_⟩
  have := h.finite
  have := h.projective
  have := h'.finite
  have := h'.projective
  simp [Module.rankAtStalk_tensorProduct, h.rank, h'.rank]

lemma tensor_left (h : HasRank R M m) (S : Type) [CommRing S] [Algebra R S] :
    HasRank S (S ⊗[R] M) m := by
  refine ⟨h.toFiniteProjective.tensor_left S, ?_⟩
  have := h.finite
  have := h.projective
  simp [Module.rankAtStalk_baseChange, h.rank]

lemma baseChange (h : HasRank R M m) {S N : Type} [CommRing S] {σ : R →+* S}
    [AddCommGroup N] [Module S N] {f : M →ₛₗ[σ] N} (hf : IsBC f) : HasRank S N m := by
  let := σ.toAlgebra
  exact (h.tensor_left S).equiv (IsBC.fromTensor (f := f) hf)

lemma of_basis {ι : Type} [Finite ι] (b : Module.Basis ι R M) : HasRank R M (Nat.card ι) := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  refine ⟨.of_instances .., fun p ↦ ?_⟩
  rcases subsingleton_or_nontrivial R with _ | _
  · exact isEmptyElim p
  let := Fintype.ofFinite ι
  simp [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_eq_card_basis b, Nat.card_eq_fintype_card]

lemma self (R : Type) [CommRing R] : HasRank R R 1 := by
  simpa using (of_basis (Module.Basis.singleton Unit R))

lemma pi (R ι : Type) [CommRing R] [Finite ι] : HasRank R (ι → R) (Nat.card ι) := by
  let := Fintype.ofFinite ι
  exact of_basis (Pi.basisFun R ι)

lemma unique [Nontrivial R] (h : HasRank R M m) (h' : HasRank R M n) : m = n := by
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  exact (h.rank p).symm.trans (h'.rank p)

lemma subsingleton (h : HasRank R M 0) : Subsingleton M := by
  have := h.finite
  have := h.projective
  exact Module.rankAtStalk_eq_zero_iff_subsingleton.mp (funext h.rank)

lemma finrank [Nontrivial R] (h : HasRank R M m) [Module.Free R M] :
    Module.finrank R M = m := by
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  simpa [Module.rankAtStalk_eq_finrank_of_free] using h.rank p

end OAI.NumberTheory.Langlands.HasRank
