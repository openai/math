module

public import OAI.NumberTheory.Langlands.QuotientPoint
public import OAI.NumberTheory.Langlands.HasRankExact

/-! Properties of the kernel bundle on affines. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M']
variable {N N' : Type} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module S N']


namespace QuotientPoint

variable {r : ℕ}

lemma split (x : QuotientPoint R M r) :
    ∃ p : M →ₗ[R] x.kernel, p.comp x.kernel.subtype = LinearMap.id := by
  have := x.hasRank.projective
  have he := LinearMap.exact_subtype_mkQ x.kernel
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    x.kernel.mkQ LinearMap.id x.kernel.mkQ_surjective
  obtain ⟨p,hp⟩ := ((he.splitInjectiveEquiv x.kernel.mkQ_surjective).symm
    (he.splitSurjectiveEquiv x.kernel.injective_subtype ⟨s,hs⟩))
  exact ⟨p,hp⟩

lemma finiteProjective_kernel (x : QuotientPoint R M r) (hm : FiniteProjective R M) :
    FiniteProjective R x.kernel := by
  obtain ⟨p, hp⟩ := x.split
  exact hm.retract _ _ hp

lemma hasRank_kernel (x : QuotientPoint R M r) {n : ℕ} (hm : HasRank R M n) :
    HasRank R x.kernel (n - r) :=
  hm.of_quotient x.hasRank

lemma isBC_kernel (x : QuotientPoint R M r) {f : M →ₛₗ[σ] M'} (hf : IsBC f) :
    IsBC (spanMapRestrict f x.kernel) := by
  obtain ⟨p, hp⟩ := x.split
  exact hf.of_retract x.kernel.subtype (x.map hf).kernel.subtype (fun _ ↦ rfl)
    ⟨p, DFunLike.congr_fun hp⟩ spanMap_spanMapRestrict

end QuotientPoint
end OAI.NumberTheory.Langlands
