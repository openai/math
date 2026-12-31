module

public import OAI.NumberTheory.Langlands.LocalChar.ArchGamma
public import OAI.NumberTheory.Langlands.LocalChar.StandardAPI
public import OAI.NumberTheory.Langlands.LocalTateAPI
import OAI.NumberTheory.Langlands.LocalChar.GammaIso
import OAI.NumberTheory.Langlands.LocalChar.FiniteGamma
import OAI.NumberTheory.Langlands.LocalChar.ZetaSymmetry
import OAI.NumberTheory.Langlands.LocalChar.ZetaContinuation

/-!
# Local Tate theory from Fourier inputs
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

class LocalInputs : Prop where
  fourier (K : Type) [NontriviallyNormedField K] [LocalFld K] : FourierInput K
  arch (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] : ArchInput K
  iso {K K' : Type}
    [NontriviallyNormedField K] [LocalFld K] [MeasurableSpace K] [BorelSpace K]
    [NontriviallyNormedField K'] [LocalFld K'] [MeasurableSpace K'] [BorelSpace K']
    {e : K ≃+* K'} (he : Continuous e) {ψ : AddCharacter K} {ψ' : AddCharacter K'}
    (hψ : ∀ x, ψ x = ψ' (e x)) (h : ψ ≠ 1) (f : K' → ℂ) :
    ψ.fourier (f ∘ e) = ψ'.fourier f ∘ e

attribute [local instance] LocalInputs.fourier LocalInputs.arch

variable [LocalInputs]

private theorem has_gamma (K : Type) [NontriviallyNormedField K] [LocalFld K] : GammaLaw K := by
  rcases LocalFld.dichotomy K with ha|ha
  · exact gammaLaw_arch
  · exact gammaLaw_finite

attribute [local instance] has_gamma

private theorem atField (K : Type) [NontriviallyNormedField K] [LocalFld K] :
    LocalTateAt K where
  integrable _ _ χ μ _ {_} hf := integrable_integrand χ μ hf
  zetaMer_apply _ _ χ μ _ {_} hf := GammaLaw.zetaMer_apply χ μ hf
  zetaNorm_entire _ _ χ μ _ {_} hf := GammaLaw.zetaNorm_entire χ μ hf
  exists_zetaMer_eq_L := GammaLaw.exists_zetaMer_eq_L
  zetaMer_FE _ _ χ {_} hψ μ _ {_} hf := GammaLaw.zetaMer_FE χ μ hψ hf
  isGamma := GammaLaw.isGamma
  epsilon_arch := fun χ ↦ (epsilon_arch χ).2
  epsilon_finite _ χ {_} hψ := epsilon_finite χ hψ
  rootNumber_unramified _ {_} h {_} hψ := Unramified.rootNumber_eq h hψ
  ord_epsilon χ {_} hψ s := (MerUnits.ord_eq_zero_iff _ _).mpr (GammaLaw.epsilon_ne_zero χ hψ s)
  coe_rootNumber χ {_} hψ := GammaLaw.coe_rootNumber χ hψ
  norm_rootNumber {_} h {_} hψ := GammaLaw.norm_rootNumber h hψ
  gamma_mul_normPow χ {_} hψ := GammaLaw.gamma_mul_normPow χ hψ
  epsilon_mul_normPow χ {_} hψ := GammaLaw.epsilon_mul_normPow χ hψ
  gamma_inv χ {_} hψ := GammaLaw.gamma_inv χ hψ
  epsilon_inv χ {_} hψ := GammaLaw.epsilon_inv χ hψ
  epsilon_scale χ {_} hψ := GammaLaw.epsilon_scale χ hψ

theorem localTheory : LocalTate where
  atField := atField
  gamma_eq_of_iso {K K'} _ _ _ _ e he {_ _ _ _} hχ hψ h := by
    borelize K K'
    refine Iso.gamma_of_fourier (e := e) ⟨he,hχ⟩ h ?_ (LocalInputs.iso he hψ h)
    rintro rfl
    exact h (AddCharacter.ext hψ)

theorem standardTests : StandardTheory where
  exists_test {K} _ _ _ _ χ := by
    rcases LocalFld.dichotomy K with ha|ha
    · have ht := χ.isLTest_arch
      refine ⟨_, ht.isLocalSB, ht.zeta _, fun hψ ↦ GammaLaw.zeta_fourier χ _ hψ ht, ?_, ?_⟩
      · rintro s rfl; rw [archTest_normPow_zero]; norm_num
      · intro _; exact (not_isArch K ha).elim
    · have ht := χ.isLTest_finiteTest
      refine ⟨_, ht.isLocalSB, ht.zeta _, fun hψ ↦ GammaLaw.zeta_fourier χ _ hψ ht, ?_, ?_⟩
      · rintro s rfl
        rw [finiteTest_unramified _ (unramified_normPow _),
          Set.indicator_of_mem (integers K).zero_mem]
        exact one_ne_zero
      · intro _ h
        exact finiteTest_unramified _ h

end OAI.NumberTheory.Langlands.LocalChar
