module

public import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
public import OAI.NumberTheory.Langlands.IsBCBasis
import OAI.NumberTheory.Langlands.HasRank.Spanning
import Mathlib.RingTheory.Localization.Free

/-! # A basis on a neighborhood -/

public section
namespace OAI.NumberTheory.Langlands

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {ι : Type} [Finite ι]

lemma HasRank.basis_open (h : HasRank R M (Nat.card ι)) (q : PrimeSpectrum R) :
    ∃ s ∉ q.asIdeal, ∀ {S N : Type} [CommRing S] [AddCommGroup N] [Module S N]
      {σ : R →+* S} (f : M →ₛₗ[σ] N), IsBC f → IsUnit (σ s) → Nonempty (Module.Basis ι S N) := by
  have := h.projective
  have := h.finite
  have := Module.finitePresentation_of_projective R M
  have bc (T : Submonoid R) :
      IsBC (toSL (Localization T) (LocalizedModule.mkLinearMap T M)) :=
    isBC_toSL_iff.mpr (IsLocalizedModule.isBaseChange T _ _)
  let T := q.asIdeal.primeCompl
  have : IsLocalRing (Localization T) := inferInstanceAs (IsLocalRing
    (Localization.AtPrime q.asIdeal))
  obtain ⟨b⟩ := (h.baseChange (bc T)).local_basis
  obtain ⟨s,hs,c,-⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    T (LocalizedModule.mkLinearMap T M) _ b
  refine ⟨s,hs,?_⟩
  intro S N _ _ _ σ f hf hu
  let τ : Localization.Away s →+* S := IsLocalization.Away.lift s hu
  have : RingHomCompTriple (algebraMap R _) τ σ := ⟨IsLocalization.Away.lift_comp ..⟩
  obtain ⟨g,hg⟩ := (bc (Submonoid.powers s)).exists_liftₛₗ τ f
  have : IsBC g := by
    apply (bc _).of_comp (ρ := σ)
    convert hf
    exact LinearMap.ext hg
  exact ⟨this.basis c⟩

end OAI.NumberTheory.Langlands
