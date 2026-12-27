module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import OAI.RingTheory.Valuation.DenseExtension
-- Supplies the discrete valuation ring instance for the completed integers.
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# From a local ring to its completed valuation ring

At a nonzero prime of a Dedekind domain, the localization maps canonically to
the valuation ring of the completion of the fraction field. We construct the
map and show that it preserves normalized valuations and uniformizers.
Every ideal of the completed valuation ring is extended from the local ring.
The residue-field isomorphism commutes with reduction.

This generalizes the completion comparison used for the finite factors in
the abelian BSD formalization.
-/

@[expose] public noncomputable section

open IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

namespace OAI.RingTheory.DedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K]
  [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

instance : IsDiscreteValuationRing (v.valuationSubringAtPrime K) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ v.ne_bot _

theorem integers_valuationSubringAtPrime :
    (v.valuation K).Integers (v.valuationSubringAtPrime K) := by
  rw [valuationSubringAtPrime_eq_valuationSubring]
  exact Valuation.valuationSubring.integers _

/-- Complete an element integral at `v`. -/
def localCompletion : v.valuationSubringAtPrime K →+* v.adicCompletionIntegers K :=
  ((algebraMap K (v.adicCompletion K)).comp
    (algebraMap (v.valuationSubringAtPrime K) K)).codRestrict _ fun x =>
      (v.valuedAdicCompletion_eq_valuation' (x : K)).trans_le
        ((integers_valuationSubringAtPrime K v).map_le_one x)

@[simp]
theorem coe_localCompletion (x : v.valuationSubringAtPrime K) :
    (localCompletion K v x : v.adicCompletion K) =
      algebraMap K (v.adicCompletion K) x := rfl

theorem algebraMap_comp_localCompletion :
    (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)).comp (localCompletion K v) =
      (algebraMap K (v.adicCompletion K)).comp
        (algebraMap (v.valuationSubringAtPrime K) K) := rfl

theorem valuation_localCompletion (x : v.valuationSubringAtPrime K) :
    Valued.v (localCompletion K v x : v.adicCompletion K) = v.valuation K x :=
  v.valuedAdicCompletion_eq_valuation' (x : K)

instance : IsLocalHom (localCompletion K v) :=
  Valuation.isLocalHom_of_value_eq (integers_valuationSubringAtPrime K v)
    (adicCompletionIntegers.integers K v) _ (valuation_localCompletion K v)

theorem map_comap_localCompletion (J : Ideal (v.adicCompletionIntegers K)) :
    (J.comap (localCompletion K v)).map (localCompletion K v) = J :=
  Valuation.map_comap_of_denseRange (integers_valuationSubringAtPrime K v)
    (adicCompletionIntegers.integers K v)
    (algebraMap K (v.adicCompletion K)) v.valuedAdicCompletion_eq_valuation'
    (v.denseRange_algebraMap K) (localCompletion K v) (coe_localCompletion K v) J

theorem map_maximalIdeal_localCompletion :
    (maximalIdeal (v.valuationSubringAtPrime K)).map (localCompletion K v) =
      maximalIdeal (v.adicCompletionIntegers K) := by
  rw [← maximalIdeal_comap (localCompletion K v), map_comap_localCompletion]

theorem irreducible_valuationSubringAtPrime_iff (x : v.valuationSubringAtPrime K) :
    Irreducible x ↔ v.valuation K x = exp (-1) :=
  Valuation.irreducible_iff_eq_exp_neg_one (integers_valuationSubringAtPrime K v)
    (v.valuation_surjective K) x

theorem irreducible_adicCompletionIntegers_iff (y : v.adicCompletionIntegers K) :
    Irreducible y ↔ Valued.v (y : v.adicCompletion K) = exp (-1) :=
  Valuation.irreducible_iff_eq_exp_neg_one (adicCompletionIntegers.integers K v)
    (v.valuedAdicCompletion_surjective K) y

@[simp]
theorem irreducible_localCompletion_iff (x : v.valuationSubringAtPrime K) :
    Irreducible (localCompletion K v x) ↔ Irreducible x := by
  rw [irreducible_adicCompletionIntegers_iff, valuation_localCompletion,
    irreducible_valuationSubringAtPrime_iff]

/-- Reduction before and after completion gives isomorphic fields. -/
def residueFieldEquivOfCompletion :
    ResidueField (v.valuationSubringAtPrime K) ≃+* ResidueField (v.adicCompletionIntegers K) :=
  RingEquiv.ofBijective (ResidueField.map (localCompletion K v)) <|
    Valuation.bijective_residueField_map_of_denseRange (integers_valuationSubringAtPrime K v)
      (adicCompletionIntegers.integers K v)
      (algebraMap K (v.adicCompletion K)) v.valuedAdicCompletion_eq_valuation'
      (v.denseRange_algebraMap K) (localCompletion K v) (coe_localCompletion K v)

theorem residueFieldEquivOfCompletion_comp_residue :
    (residueFieldEquivOfCompletion K v).toRingHom.comp (residue _) =
      (residue _).comp (localCompletion K v) :=
  ResidueField.map_comp_residue (localCompletion K v)

end OAI.RingTheory.DedekindDomain

end
