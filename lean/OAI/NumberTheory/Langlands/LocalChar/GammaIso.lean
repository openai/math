module

public import OAI.NumberTheory.Langlands.LocalChar.ZetaTest
public import OAI.NumberTheory.Langlands.LocalChar.Iso

/-!
# Invariance of Tate gamma under field isomorphism
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open Langlands

open _root_.MeasureTheory

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable {K' : Type} [NontriviallyNormedField K'] [LocalFld K']

variable {e : K ≃+* K'} {χ : LocalChar K} {χ' : LocalChar K'}

local notation "U(" e ")" => Units.mapEquiv (RingEquiv.toMulEquiv e)

private def equiv (he : Continuous e) : Kˣ ≃ₜ* K'ˣ where
  __ := U(e)
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
    (he.comp Units.continuous_val)
  continuous_invFun := Units.isEmbedding_val₀.continuous_iff.mpr
    ((e.continuous_symm_of_continuous_local he).comp Units.continuous_val)

variable [MeasurableSpace K] [BorelSpace K] [MeasurableSpace K'] [BorelSpace K']

lemma Iso.zeta_map (h : Iso e χ χ') (μ : Measure Kˣ) (f : K' → ℂ) (s : ℂ) :
    χ'.zeta (μ.map U(e)) f s = χ.zeta μ (f ∘ e) s := by
  unfold zeta
  have he : MeasurableEmbedding U(e) :=
    (equiv h.cont).toHomeomorph.measurableEmbedding
  rw [he.integral_map]
  congr 1; funext x
  rw [integrand, integrand, h.apply x, (iso_normPow h.cont s).apply x]
  rfl

lemma Iso.gamma_of_fourier [GammaLaw K] [GammaLaw K']
    (h : Iso e χ χ') {ψ : AddCharacter K} {ψ' : AddCharacter K'}
    (hψ : ψ ≠ 1) (hψ' : ψ' ≠ 1)
    (hf : ∀ f : K' → ℂ, ψ.fourier (f ∘ e) = ψ'.fourier f ∘ e) :
    χ.gamma ψ = χ'.gamma ψ' := by
  let e' : K ≃ₜ+ K' := ⟨e.toAddEquiv, h.cont, h.symm.cont⟩
  let μ : Measure Kˣ := Measure.haar
  have hm : (μ.map U(e)).IsHaarMeasure :=
    Measure.isHaarMeasure_map μ U(e).toMonoidHom (map_continuous (equiv h.cont)) U(e).surjective
      (equiv h.cont).toHomeomorph.map_cocompact.le
  obtain ⟨f,ht⟩ := GammaLaw.exists_test χ' (μ.map U(e))
  refine ext_strip χ' fun s hs ↦ mul_right_cancel₀ (ht.ne_zero hs.1) ?_
  rw [← GammaLaw.isGamma χ' hψ' _ hm _ ht.isLocalSB _ hs,
    h.inv.zeta_map, h.zeta_map, ← hf]
  exact (GammaLaw.isGamma χ hψ μ (by unfold μ; infer_instance) _ (ht.isLocalSB.comp e')
      s (by rwa [h.exponent])).symm

end OAI.NumberTheory.Langlands.LocalChar
