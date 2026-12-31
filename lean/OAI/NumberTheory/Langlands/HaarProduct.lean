module

public import OAI.NumberTheory.Langlands.Adele.Haar
public import OAI.NumberTheory.Langlands.GlobalCharacter
import OAI.NumberTheory.Langlands.FourierUltra
import OAI.NumberTheory.Langlands.AddCharacter.FourierInversion
import OAI.NumberTheory.Langlands.GlobalCharacterTheory
import OAI.NumberTheory.Langlands.RestrictedProduct.Haar
import OAI.NumberTheory.Langlands.ProductFormula
import OAI.NumberTheory.Langlands.StdCharacterLocal

/-!
# Product of local self-dual measures
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

open _root_.MeasureTheory _root_.OAI.NumberTheory.Langlands.MeasureTheory

namespace AddCharacter.IsGlobal

variable {ψ : AddCharacter (Adele K)}

theorem eventually_haar_ring (hψ : ψ.IsGlobal) :
    ∀ᶠ v in cofinite, (ψ.loc v).haar (v.ring : Set _) = 1 := by
  rw [Place.eventually_iff_finite]
  filter_upwards [hψ.eventually_conductor_eq_zero] with v hv
  exact AddCharacter.haar_integers_eq_one (hψ.loc_ne_one _) hv

end AddCharacter.IsGlobal

variable (K)

theorem eventually_stdCharacter_haar :
    ∀ᶠ v : Place K in cofinite, (stdCharacter v.Comp).haar (v.ring : Set _) = 1 := by
  simpa only [Adele.stdCharacter_loc] using (Adele.stdCharacter_isGlobal K).eventually_haar_ring

theorem Adele.isProductMeasure_haar :
    RestrictedProduct.IsProductMeasure _
      (fun v => (Langlands.stdCharacter v.Comp).haar) (haar K) := by
  have h := eventually_stdCharacter_haar K
  have hh := RestrictedProduct.isAddHaarMeasure Place.isOpen_ring h
  rw [haar, Measure.ensureAddHaar_eq (isAddHaarMeasureForMapOrZero_iff_of_ae.mpr hh)]
  exact RestrictedProduct.isProductMeasure Place.isOpen_ring h

variable {K}

open scoped ENNReal

theorem AddCharacter.IsGlobal.isProductMeasure {ψ : AddCharacter (Adele K)} (hψ : ψ.IsGlobal) :
    RestrictedProduct.IsProductMeasure _
      (fun v => (ψ.loc v).haar) (Adele.haar K) := by
  obtain ⟨a, ha⟩ := (Adele.stdCharacter_isGlobal K).exists_scale hψ
  let b := Idele.principal K a
  let c (v : Place K) := modulus v.Comp (b v)
  have hm : HasProd c 1 := by simpa [c, b] using Idele.hasProd_modulus_val b
  have he : ∀ᶠ v in cofinite, c v = 1 :=
    b.eventually_modulusUnits.mono (fun v hv => congrArg Units.val hv)
  have eq (v : Place K) :
      (ψ.loc v).haar = (c v).sqrt • (stdCharacter v.Comp).haar := by
    rw [← ha, AddCharacter.scale_loc, Adele.stdCharacter_loc]
    exact AddCharacter.haar_scale (stdCharacter_ne_one _) (b v)
  intro s ms hs
  obtain ⟨T, hT⟩ := RestrictedProduct.exists_finset_of_cofinite
    (((hs.and (eventually_stdCharacter_haar K)).and hψ.eventually_haar_ring).and he)
  have hprod : ∏ v ∈ T, c v = 1 := by
    rw [← hm.tprod_eq]
    exact (tprod_eq_prod (fun v hv => (hT v hv).2)).symm
  rw [Adele.isProductMeasure_haar K s ms hs, tprod_eq_prod (s := T), tprod_eq_prod (s := T)]
  · have sm (x : ℝ≥0) (y : ℝ≥0∞) : x • y = (x : ℝ≥0∞) * y := rfl
    have hsq : ∏ v ∈ T, (c v).sqrt = 1 := by
      have : (∏ v ∈ T, (c v).sqrt)^2 = 1 := by simp [← Finset.prod_pow, hprod]
      simpa using congrArg NNReal.sqrt this
    simp only [eq, Measure.smul_apply, sm, Finset.prod_mul_distrib,
      ← ENNReal.ofNNReal_finsetProd, hsq, ENNReal.coe_one, one_mul]
  · intro v hv; rw [(hT v hv).1.1.1, (hT v hv).1.2]
  · intro v hv; rw [(hT v hv).1.1.1, (hT v hv).1.1.2]

end OAI.NumberTheory.Langlands
