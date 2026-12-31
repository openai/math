module

public import OAI.NumberTheory.Langlands.PlacesBasic
public import OAI.NumberTheory.Langlands.Place.Finprod
import OAI.NumberTheory.Langlands.FinPlace.MathlibFinite
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! Product formula with the Haar normalizations of absolute values. -/

public section

open NumberField Filter

namespace OAI.NumberTheory.Langlands.Place

open Langlands

variable {K : Type} [Field K] [NumberField K] {x : K}

lemma eventually_modulus_eq_one (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, modulus v.Comp (algebraMap K _ x) = 1 := by
  filter_upwards [eventually_abv_eq_one hx] with v hv
  rw [← NNReal.coe_inj, coe_modulus, norm_algebraMap, hv, one_pow, NNReal.coe_one]

lemma product_formula_real (hx : x ≠ 0) :
    ∏ᶠ v : Place K, (modulus v.Comp (algebraMap K _ x) : ℝ) = 1 := by
  have hi (v : InfinitePlace K) :
      (modulus v.toPlace.Comp (algebraMap K _ x) : ℝ) = v x ^ v.mult := by
    rw [coe_modulus, norm_algebraMap, abv_infinite, v.absDegree_comp]
  rw [finprod_split]
  · simp only [hi, FinPlace.coe_modulus_alg]
    exact (congrArg (_ * ·) (finprod_comp_equiv
      FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x))).trans (prod_abs_eq_one hx)
  · exact eventually_cofinite.mp ((eventually_modulus_eq_one hx).mono (fun _ h => by simp [h]))

lemma product_formula (hx : x ≠ 0) :
    ∏ᶠ v : Place K, modulus v.Comp (algebraMap K _ x) = 1 :=
  NNReal.coe_injective ((map_finprod NNReal.toRealHom
    (eventually_cofinite.mp (eventually_modulus_eq_one hx))).trans (product_formula_real hx))

end OAI.NumberTheory.Langlands.Place
