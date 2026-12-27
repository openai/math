module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-!
# Isomorphic Dedekind domains and their local rings

At corresponding primes the isomorphism extends to the two valuation
rings. The extension is the restriction of any compatible map between
the fields of fractions. Such a map also preserves the adic valuations.
-/

@[expose] public noncomputable section

open IsDedekindDomain HeightOneSpectrum

namespace OAI.RingTheory.DedekindDomain

variable {R S : Type*} [CommRing R] [CommRing S]
  (e : R ≃+* S) (v : HeightOneSpectrum R)

theorem map_primeCompl :
    v.asIdeal.primeCompl.map e.toMonoidHom = (equivOfRingEquiv e v).asIdeal.primeCompl :=
  Submonoid.map_equiv_eq_comap_symm e.toMulEquiv _

variable [IsDedekindDomain R] [IsDedekindDomain S]
  (K L : Type*) [Field K] [Field L] [Algebra R K] [Algebra S L]
  [IsFractionRing R K] [IsFractionRing S L]

/-- The isomorphism of valuation rings at corresponding primes. -/
def valuationSubringEquiv :
    v.valuationSubringAtPrime K ≃+* (equivOfRingEquiv e v).valuationSubringAtPrime L :=
  IsLocalization.ringEquivOfRingEquiv _ _ e (map_primeCompl e v)

theorem valuationSubringEquiv_algebraMap (x : R) :
    valuationSubringEquiv e v K L (algebraMap R _ x) = algebraMap S _ (e x) :=
  IsLocalization.ringEquivOfRingEquiv_eq (map_primeCompl e v) x

variable {K L}

theorem algebraMap_comp_valuationSubringEquiv (s : K →+* L)
    (h : (algebraMap S L).comp e.toRingHom = s.comp (algebraMap R K)) :
    (algebraMap _ L).comp (valuationSubringEquiv e v K L).toRingHom =
      s.comp (algebraMap (v.valuationSubringAtPrime K) K) := by
  apply IsLocalization.ringHom_ext v.asIdeal.primeCompl
  ext x
  change algebraMap _ L (valuationSubringEquiv e v K L (algebraMap R _ x)) =
    s (algebraMap _ K (algebraMap R (v.valuationSubringAtPrime K) x))
  rw [valuationSubringEquiv_algebraMap, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]
  exact DFunLike.congr_fun h x

theorem intValuation_equivOfRingEquiv (x : R) :
    (equivOfRingEquiv e v).intValuation (e x) = v.intValuation x := by
  by_cases hx : x = 0
  · simp [hx]
  let f : Ideal R ≃* Ideal S :=
    { e.idealComapOrderIso.symm.toEquiv with map_mul' := map_mul (Ideal.mapHom e) }
  have hv : (equivOfRingEquiv e v).asIdeal = f v.asIdeal := Ideal.comap_symm e
  have he : f (Ideal.span {x}) = Ideal.span {e x} :=
    (Ideal.map_span e {x}).trans (by rw [Set.image_singleton])
  rw [intValuation_eq_exp_neg_multiplicity _ ((map_ne_zero_iff e e.injective).mpr hx),
    intValuation_eq_exp_neg_multiplicity _ hx, hv, ← he, multiplicity_map_eq f]

theorem valuation_equivOfRingEquiv (s : K →+* L)
    (h : (algebraMap S L).comp e.toRingHom = s.comp (algebraMap R K)) (z : K) :
    (equivOfRingEquiv e v).valuation L (s z) = v.valuation K z := by
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective R z
  have he (r : R) :
      (equivOfRingEquiv e v).valuation L (s (algebraMap R K r)) =
        v.valuation K (algebraMap R K r) := by
    rw [show s (algebraMap R K r) = algebraMap S L (e r) from DFunLike.congr_fun h.symm r,
      valuation_of_algebraMap, valuation_of_algebraMap, intValuation_equivOfRingEquiv]
  rw [map_div₀, map_div₀, map_div₀, he, he]

end OAI.RingTheory.DedekindDomain
