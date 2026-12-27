module

public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Smoothness after localization

For a finitely presented algebra, inverting an element gives a smooth algebra
exactly when that element vanishes on the complement of the smooth locus.
In particular, elements defining smooth basic opens are closed under taking
the radical of the ideal they generate.
-/

namespace OAI.RingTheory.Smooth

public section

open _root_.Algebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [FinitePresentation R A]

theorem localizationAway_iff_mem_vanishingIdeal (f : A) :
    Algebra.Smooth R (Localization.Away f) ↔
      f ∈ PrimeSpectrum.vanishingIdeal (smoothLocus R A)ᶜ := by
  rw [← basicOpen_subset_smoothLocus_iff_smooth, PrimeSpectrum.mem_vanishingIdeal]
  exact ⟨fun h x hx => not_not.mp fun e => hx (h e), fun h x hx => not_not.mp fun e => hx (h x e)⟩

theorem localizationAway_of_mem_radical_span {s : Set A} {f : A}
    (hs : ∀ x ∈ s, Algebra.Smooth R (Localization.Away x)) (hf : f ∈ (Ideal.span s).radical) :
    Algebra.Smooth R (Localization.Away f) := by
  rw [localizationAway_iff_mem_vanishingIdeal, PrimeSpectrum.mem_vanishingIdeal]
  intro x hx
  refine x.isPrime.radical_le_iff.mpr (Ideal.span_le.mpr ?_) hf
  intro g hg
  have h := (localizationAway_iff_mem_vanishingIdeal g).mp (hs g hg)
  exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp h x hx

end

public section

open _root_.Algebra

/-- Inverting the selected Jacobian minor gives a standard smooth algebra. -/
theorem isStandardSmooth_of_isLocalization_jacobian
    {R S ι σ : Type*} [CommRing R] [CommRing S] [Algebra R S] [Finite ι] [Finite σ]
    (P : PreSubmersivePresentation R S ι σ) (L : Type*) [CommRing L]
    [Algebra S L] [Algebra R L] [IsScalarTower R S L] [IsLocalization.Away P.jacobian L] :
    Algebra.IsStandardSmooth R L := by
  let Q : PreSubmersivePresentation S L Unit Unit :=
    PreSubmersivePresentation.localizationAway L P.jacobian
  have hu : IsUnit (algebraMap S L P.jacobian) :=
    IsLocalization.Away.algebraMap_isUnit P.jacobian
  let P' : SubmersivePresentation R L (Unit ⊕ ι) (Unit ⊕ σ) :=
    { toPreSubmersivePresentation := Q.comp P
      jacobian_isUnit := by
        rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian]
        rw [Algebra.smul_def, PreSubmersivePresentation.localizationAway_jacobian]
        exact hu.mul hu }
  exact P'.isStandardSmooth

end

end OAI.RingTheory.Smooth
