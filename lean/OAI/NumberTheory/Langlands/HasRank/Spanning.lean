module

public import OAI.NumberTheory.Langlands.HasRankExact

/-! # Bases from ranks -/

public section

namespace OAI.NumberTheory.Langlands.HasRank
open Module Submodule

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {ι : Type} [Finite ι]

lemma basis_of_spanning (h : HasRank R M (Nat.card ι))
    {v : ι → M} (hv : span R (Set.range v) = ⊤) :
    ∃ b : Basis ι R M, ∀ i, b i = v i := by
  let := Fintype.ofFinite ι
  let b := Pi.basisFun R ι
  let L := b.constr R v
  have hl (i : ι) : L (b i) = v i := b.constr_basis R v i
  have hs : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hv, span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hl i⟩
  let e := LinearEquiv.ofBijective L ⟨(HasRank.pi ..).injective_of_surjective h hs, hs⟩
  refine ⟨b.map e, fun i => ?_⟩
  rw [Basis.map_apply]
  exact hl i

lemma local_basis [IsLocalRing R] (h : HasRank R M (Nat.card ι)) :
    Nonempty (Basis ι R M) := by
  have := h.finite
  have := h.projective
  have : Module.Free R M := Module.free_of_flat_of_isLocalRing
  exact ⟨(Module.finBasisOfFinrankEq R M h.finrank).reindex (Finite.equivFin ι).symm⟩

end OAI.NumberTheory.Langlands.HasRank
