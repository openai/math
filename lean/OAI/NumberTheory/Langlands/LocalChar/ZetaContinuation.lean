module

public import OAI.NumberTheory.Langlands.LocalTateAPI
public import OAI.NumberTheory.Langlands.LocalChar.ZetaTest
import OAI.NumberTheory.Langlands.LocalChar.LocalLBasic
import OAI.Analysis.Langlands.MellinIntegral

/-!
# Continuation of local Tate integrals

After dividing by L, glue on the strip using the FE.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open Analysis.Langlands

open _root_.MeasureTheory MerUnits Filter

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable [MeasurableSpace K] [BorelSpace K]
variable {f : K → ℂ}

lemma analyticAt_zeta (χ : LocalChar K) (μ : Measure Kˣ) [μ.IsHaarMeasure]
    (hf : IsLocalSB f) {s : ℂ} (hs : 0 < s.re + χ.exponent) :
    AnalyticAt ℂ (χ.zeta μ f) s := by
  unfold zeta
  refine analyticAt_expIntegral (fun x ↦ Real.log (modulus K x.val)) (fun w x ↦ ?_) ?_
  · simp [integrand, coe_normPow, mul_comm]
  · exact ((Complex.continuous_re.add continuous_const).continuousAt.eventually
      (lt_mem_nhds hs)).mono (fun w hw ↦ χ.integrable_integrand μ hf hw)

lemma analyticAt_zeta_div (χ : LocalChar K) (μ : Measure Kˣ) [μ.IsHaarMeasure]
    (hf : IsLocalSB f) {s : ℂ} (hs : 0 < s.re + χ.exponent) :
    AnalyticAt ℂ (fun w ↦ χ.zeta μ f w / χ.L w) s :=
  (χ.analyticAt_zeta μ hf hs).div
    (Mer.analyticAt_of_ne_zero (f := χ.L.val) (χ.L_ne_zero hs)) (χ.L_ne_zero hs)

private lemma glue {r : ℝ} (F G : ℂ → ℂ)
    (hF : ∀ s : ℂ, 0 < s.re + r → AnalyticAt ℂ F s)
    (hG : ∀ s : ℂ, s.re + r < 1 → AnalyticAt ℂ G s)
    (he : ∀ s : ℂ, s.re + r ∈ Set.Ioo 0 1 → F s = G s) :
    ∃ g : Mer, (∀ s : ℂ, AnalyticAt ℂ g s) ∧ ∀ s : ℂ, 0 < s.re + r → g s = F s := by
  let f (s : ℂ) := if 0 < s.re + r then F s else G s
  have ha (s) : AnalyticAt ℂ f s := by
    have hc : ContinuousAt (fun w : ℂ ↦ w.re + r) s := by fun_prop
    by_cases hs : 0 < s.re + r
    · exact (hF s hs).congr ((hc.eventually (lt_mem_nhds hs)).mono fun w hw ↦
        (ite_eq_left hw).symm)
    · have hs' : s.re + r < 1 := by linarith
      apply (hG s hs').congr
      filter_upwards [hc.eventually (gt_mem_nhds hs')] with w hw
      unfold f
      split
      · exact (he w ⟨‹_›, hw⟩).symm
      · rfl
  exact ⟨.ofEntire f ha, ha, fun s hs ↦ ite_eq_left hs⟩

namespace GammaLaw

variable [FourierInput K] [GammaLaw K]
variable (χ : LocalChar K) (μ : Measure Kˣ) [μ.IsHaarMeasure]

private lemma exists_entire (hf : IsLocalSB f) :
    ∃ g : Mer, (∀ s, AnalyticAt ℂ g s) ∧
      ∀ s : ℂ, 0 < s.re + χ.exponent → g s = χ.zeta μ f s / χ.L s := by
  obtain ⟨ψ, hψ⟩ := FourierInput.exists_character (K := K)
  let G := fun w : ℂ ↦ χ⁻¹.zeta μ (ψ.fourier f) (1-w) / χ⁻¹.L (1-w) / χ.epsilon ψ w
  refine glue _ G (fun s hs ↦ χ.analyticAt_zeta_div μ hf hs) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · have h := χ⁻¹.analyticAt_zeta_div μ (FourierInput.transform hψ hf)
      ((dual_pos _ _).mpr hs)
    exact (h.comp (analyticAt_const.sub analyticAt_id)).div
      (Mer.analyticAt_of_ne_zero (f := (χ.epsilon ψ).val) (epsilon_ne_zero χ hψ s))
      (epsilon_ne_zero χ hψ s)
  · have he := epsilon_ne_zero χ hψ s
    have hL := χ.L_ne_zero hs.1
    have hL' := χ⁻¹.L_ne_zero ((dual_pos _ _).mpr hs.2)
    unfold G
    rw [isGamma χ hψ μ inferInstance f hf s hs, gamma_apply _ hψ hs.1]
    field_simp

private lemma continuation (hf : IsLocalSB f) :
    (∀ s : ℂ, 0 < s.re + χ.exponent → χ.zetaMer μ f s = χ.zeta μ f s) ∧
      ∀ s, AnalyticAt ℂ (χ.zetaNorm μ f) s := by
  obtain ⟨g, ha, he⟩ := exists_entire χ μ hf
  have he' (s : ℂ) (hs : 0 < s.re + χ.exponent) :
      (g * χ.L.val) s = χ.zeta μ f s := by
    rw [Mer.mul_apply_right g (show χ.L.val s ≠ 0 from χ.L_ne_zero hs), he s hs, val_apply,
      div_mul_cancel₀ _ (χ.L_ne_zero hs)]
  have h := χ.zetaMer_spec_of_exists μ f ⟨_, he'⟩
  have heq : χ.zetaMer μ f = g * χ.L.val :=
    mer_ext_strip χ (fun s hs ↦ (h s hs.1).trans (he' s hs.1).symm)
  refine ⟨h, ?_⟩
  rw [zetaNorm, heq, mul_div_cancel_right₀ _ χ.L.val_ne_zero]
  exact ha

lemma zetaMer_apply (hf : IsLocalSB f) {s : ℂ} (hs : 0 < s.re + χ.exponent) :
    χ.zetaMer μ f s = χ.zeta μ f s :=
  (continuation χ μ hf).1 s hs

lemma zetaNorm_entire (hf : IsLocalSB f) (s : ℂ) :
    AnalyticAt ℂ (χ.zetaNorm μ f) s :=
  (continuation χ μ hf).2 s

lemma zetaMer_eq_L (ht : χ.IsLTest μ f) : χ.zetaMer μ f = χ.L.val :=
  mer_ext_strip χ (fun s hs ↦ (zetaMer_apply _ _ ht.isLocalSB hs.1).trans (ht.zeta s hs.1))

lemma exists_zetaMer_eq_L : ∃ f, IsLocalSB f ∧ χ.zetaMer μ f = χ.L.val := by
  obtain ⟨f, ht⟩ := exists_test χ μ
  exact ⟨f, ht.isLocalSB, zetaMer_eq_L χ μ ht⟩

lemma zetaMer_FE {ψ : AddCharacter K} (hψ : ψ ≠ 1) (hf : IsLocalSB f) :
    (χ⁻¹.zetaMer μ (ψ.fourier f)).reflect 1 = (χ.gamma ψ).val * χ.zetaMer μ f := by
  apply mer_ext_strip χ
  intro s hs
  have hγ : (χ.gamma ψ).val s ≠ 0 := gamma_ne_zero χ hψ hs
  rw [Mer.reflect_apply, Mer.mul_apply_left hγ, zetaMer_apply _ _ (FourierInput.transform hψ hf)
    ((dual_pos _ _).mpr hs.2), zetaMer_apply _ _ hf hs.1]
  exact isGamma χ hψ μ inferInstance f hf s hs

/-- For a test giving the local L-factor, evaluate also the zeta integral
of the transform on the whole half plane of convergence. -/
lemma zeta_fourier {ψ : AddCharacter K} (hψ : ψ ≠ 1) (ht : χ.IsLTest μ f)
    {s : ℂ} (hs : s.re + χ.exponent < 1) :
    χ⁻¹.zeta μ (ψ.fourier f) (1-s) = χ.epsilon ψ s * χ⁻¹.L (1-s) := by
  have h := zetaMer_FE χ μ hψ ht.isLocalSB
  rw [zetaMer_eq_L χ μ ht, ← map_mul] at h
  rw [← zetaMer_apply _ _ (FourierInput.transform hψ ht.isLocalSB) ((dual_pos _ _).mpr hs),
    ← Mer.reflect_apply, h, val_apply, gamma_eq, div_mul_cancel, mul_apply_left
      (epsilon_ne_zero χ hψ s), reflect_apply]

end GammaLaw
end OAI.NumberTheory.Langlands.LocalChar
