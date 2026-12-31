module

public import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import Mathlib.RingTheory.LocalProperties.FinitePresentation

/-! # Locality of being a vector bundle of given rank -/

public section
namespace OAI.NumberTheory.Langlands
open Module

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

lemma HasRank.of_principal_locus (h : ∀ q : PrimeSpectrum R,
    ∃ s ∉ q.asIdeal, HasRank (Localization.Away s) (LocalizedModule.Away s M) n) :
    HasRank R M n := by
  let D : Set R := {s | HasRank (Localization.Away s) (LocalizedModule.Away s M) n}
  have hd : Ideal.span D = ⊤ := by
    by_contra hd
    obtain ⟨q,hq,le⟩ := Ideal.exists_le_maximal _ hd
    obtain ⟨s,hs,r⟩ := h ⟨q,inferInstance⟩
    exact hs (le (Ideal.subset_span r))
  have : FinitePresentation R M :=
    .of_localizationSpan D hd (by
      rintro ⟨s,r⟩
      change HasRank _ _ n at r
      have := r.finite; have := r.projective
      exact finitePresentation_of_projective _ _)
  have hr (q : Ideal R) [q.IsPrime] :
      HasRank (Localization.AtPrime q) (LocalizedModule q.primeCompl M) n := by
    obtain ⟨s,hs,r⟩ := h ⟨q,inferInstance⟩
    let Q := Localization.AtPrime q
    have hu : IsUnit (algebraMap R Q s) := IsLocalization.map_units Q (⟨s,hs⟩ : q.primeCompl)
    let τ : Localization.Away s →+* Q := IsLocalization.Away.lift s hu
    have : RingHomCompTriple (algebraMap R _) τ (algebraMap R Q) :=
      ⟨IsLocalization.Away.lift_comp ..⟩
    have bc (T : Submonoid R) := isBC_toSL_iff.mpr (LocalizedModule.isBaseChange T M)
    obtain ⟨g,hg⟩ := (bc (Submonoid.powers s)).exists_liftₛₗ τ
      (toSL Q (LocalizedModule.mkLinearMap q.primeCompl M))
    have : IsBC g := by
      apply (bc _).of_comp (ρ := algebraMap R Q)
      convert bc q.primeCompl
      exact LinearMap.ext hg
    exact r.baseChange this
  refine ⟨⟨inferInstance, projective_of_localization_maximal (fun q _ ↦ (hr q).projective)⟩,
    fun q ↦ ?_⟩
  have := (hr q.asIdeal).finite
  have := (hr q.asIdeal).projective
  have : Free (Localization.AtPrime q.asIdeal) (LocalizedModule q.asIdeal.primeCompl M) :=
    free_of_flat_of_isLocalRing
  exact (hr q.asIdeal).finrank

lemma HasRank.to_principal_locus (s : R) {P : Type} [AddCommGroup P]
    [Module (Localization.Away s) P] (h : HasRank (Localization.Away s) P n)
    {f : M →ₛₗ[algebraMap R (Localization.Away s)] P} (hf : IsBC f) :
    HasRank (Localization.Away s) (LocalizedModule.Away s M) n :=
  h.equiv (hf.compare (isBC_toSL_iff.mpr (LocalizedModule.isBaseChange _ _)))

end OAI.NumberTheory.Langlands
