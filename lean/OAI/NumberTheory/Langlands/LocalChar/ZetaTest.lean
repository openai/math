module

public import OAI.NumberTheory.Langlands.LocalChar.ZetaPair
public import OAI.NumberTheory.Langlands.LocalChar.Epsilon
import OAI.NumberTheory.Langlands.LocalChar.LocalLBasic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Determining local factors by a single test
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open _root_.MeasureTheory Filter MerUnits

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable {χ : LocalChar K} {ψ : AddCharacter K}

lemma mer_ext_strip (χ : LocalChar K) {g h : Mer}
    (H : ∀ s : ℂ, s.re + χ.exponent ∈ Set.Ioo 0 1 → g s = h s) : g = h := by
  apply Mer.eq_of_eventuallyEq (z := 1/2 - χ.exponent)
  apply eventually_nhdsWithin_of_eventually_nhds
  have h : (1/2 - (χ.exponent : ℂ)).re + χ.exponent ∈ Set.Ioo 0 1 := by norm_num
  exact ((Complex.continuous_re.add continuous_const).continuousAt.eventually
    (isOpen_Ioo.mem_nhds h)).mono H

lemma ext_strip (χ : LocalChar K) {g h : MerUnits}
    (H : ∀ s : ℂ, s.re + χ.exponent ∈ Set.Ioo 0 1 → g s = h s) : g = h :=
  val_injective (mer_ext_strip χ H)

section Test
variable [m : MeasurableSpace K]

/-- A test giving exactly the local L-factor, for a given Haar normalization. -/
structure IsLTest (χ : LocalChar K) (μ : Measure Kˣ) (f : K → ℂ) : Prop where
  isLocalSB : IsLocalSB f
  zeta (s : ℂ) (hs : 0 < s.re + χ.exponent) : χ.zeta μ f s = χ.L s


variable {μ : Measure Kˣ} {f : K → ℂ} {G H : MerUnits}

lemma IsLTest.ne_zero (ht : χ.IsLTest μ f) {s : ℂ} (hs : 0 < s.re + χ.exponent) :
    χ.zeta μ f s ≠ 0 := by rw [ht.zeta s hs]; exact χ.L_ne_zero hs

variable [bk : BorelSpace K] [hm : μ.IsHaarMeasure]

lemma IsLTest.unique (ht : χ.IsLTest μ f) (hG : χ.IsGamma ψ G) (hH : χ.IsGamma ψ H) :
    G = H :=
  ext_strip χ (fun s hs ↦ mul_right_cancel₀ (ht.ne_zero hs.1)
    ((hG μ hm f ht.isLocalSB s hs).symm.trans (hH μ hm f ht.isLocalSB s hs)))

lemma IsLTest.gamma_eq (ht : χ.IsLTest μ f) (hG : χ.IsGamma ψ G) : χ.gamma ψ = G :=
  ht.unique (χ.isGamma_gamma_of_exists ψ ⟨_, hG⟩) hG

variable [FourierInput K]

lemma IsLTest.change_measure (ht : χ.IsLTest μ f) (ν : Measure Kˣ) [ν.IsHaarMeasure] :
    ∃ g, χ.IsLTest ν g := by
  let c := μ.haarScalarFactor ν
  have h : μ = c • ν := Measure.isMulLeftInvariant_eq_smul_of_regular μ ν
  refine ⟨_, FourierInput.const_mul ht.isLocalSB (c : ℂ), fun s hs ↦ ?_⟩
  rw [zeta_const_mul, ← zeta_smul_measure, ← h, ht.zeta s hs]

/-- To prove the FE with a specified factor it suffices to do so for one
test giving the local L-factor. -/
lemma IsLTest.isGamma (ht : χ.IsLTest μ f) (hψ : ψ ≠ 1)
    (he : ∀ s : ℂ, s.re + χ.exponent ∈ Set.Ioo 0 1 →
      χ⁻¹.zeta μ (ψ.fourier f) (1-s) = G s * χ.zeta μ f s) :
    χ.IsGamma ψ G := by
  intro m' bk'
  have : m' = m := (@BorelSpace.measurable_eq K _ m' bk').trans
    (@BorelSpace.measurable_eq K _ m bk).symm
  subst m'
  intro ν _ g hg s hs
  have h := zeta_pair μ χ hψ hg ht.isLocalSB hs
  rw [he _ hs, mul_right_comm] at h
  rw [Measure.isMulLeftInvariant_eq_smul_of_regular ν μ, zeta_smul_measure,
    zeta_smul_measure, mul_right_cancel₀ (ht.ne_zero hs.1) h, mul_left_comm]

/-- Compute epsilon from the zeta integral of the transformed test. -/
lemma IsLTest.epsilon_eq (ht : χ.IsLTest μ f) (hψ : ψ ≠ 1)
    (he : ∀ s : ℂ, s.re + χ.exponent ∈ Set.Ioo 0 1 →
      χ⁻¹.zeta μ (ψ.fourier f) (1-s) = H s * χ⁻¹.L (1-s)) :
    χ.IsGamma ψ (χ.gamma ψ) ∧ χ.epsilon ψ = H := by
  have h : χ.IsGamma ψ (H * χ⁻¹.L.reflect 1 / χ.L) := by
    apply ht.isGamma hψ
    intro s hs
    have he₂ : χ⁻¹.L.reflect 1 s ≠ 0 :=
      χ⁻¹.L_ne_zero ((dual_pos χ s).mpr hs.2)
    rw [he s hs, ht.zeta s hs.1, div_apply _ (χ.L_ne_zero hs.1),
      div_mul_cancel₀ _ (χ.L_ne_zero hs.1), mul_apply_right _ he₂, reflect_apply]
  rw [epsilon, ht.gamma_eq h, div_mul_cancel, mul_div_cancel_right]
  exact ⟨h, rfl⟩

end Test

/-- Change factor under scaling the additive character by `a`. -/
@[expose] def scaleFactor (χ : LocalChar K) (a : Kˣ) : MerUnits :=
  const (χ a) * (expLinear (Real.log (modulus K a))).translate (-(1/2))

lemma scaleFactor_apply (χ : LocalChar K) (a : Kˣ) (s : ℂ) :
    χ.scaleFactor a s = χ a * (normPow K (s-1/2) a : ℂ) := by
  simp only [scaleFactor, const_mul_apply, translate_apply, expLinear_apply, coe_normPow]
  ring_nf

lemma scaleFactor_ne_zero (χ : LocalChar K) (a : Kˣ) (s : ℂ) : χ.scaleFactor a s ≠ 0 := by
  rw [scaleFactor_apply]
  exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)

lemma normPow_half_apply (a : Kˣ) :
    (normPow K (1/2) a : ℂ) = Real.sqrt (modulus K a) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (modulus_pos K a), coe_normPow]
  push_cast
  rw [mul_comm]

lemma IsGamma.scale [FourierInput K] {G : MerUnits}
    (h : χ.IsGamma ψ G) (hψ : ψ ≠ 1) (a : Kˣ) :
    χ.IsGamma (ψ.scale a) (χ.scaleFactor a * G) := by
  intro _ _ μ hm f hf s hs
  rw [funext (FourierInput.scale hψ a f), zeta_const_mul, zeta_scale, h μ hm f hf s hs,
    mul_apply_left (scaleFactor_ne_zero χ a s), scaleFactor_apply, ← normPow_half_apply]
  rw [show s - 1/2 = 1/2 + -(1-s) by ring, normPow_add, normPow_neg]
  simp [ContinuousMonoidHom.inv_apply]
  ring

lemma IsLTest.scale [FourierInput K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure Kˣ} [μ.IsHaarMeasure] {f : K → ℂ}
    (ht : χ.IsLTest μ f) (hψ : ψ ≠ 1) (h : χ.IsGamma ψ (χ.gamma ψ)) (a : Kˣ) :
    χ.IsGamma (ψ.scale a) (χ.gamma (ψ.scale a)) ∧
    χ.epsilon (ψ.scale a) = χ.scaleFactor a * χ.epsilon ψ := by
  have h' : χ.IsGamma (ψ.scale a) _ := h.scale hψ a
  rw [epsilon, ht.gamma_eq h']
  exact ⟨h', by rw [epsilon, mul_assoc, mul_div_assoc]⟩

/-- Auxiliary class capturing what's needed from the test calculations in
both cases (archimedean or nonarchimedean). -/
class GammaLaw (K : Type) [NontriviallyNormedField K] [LocalFld K] : Prop where
  isGamma (χ : LocalChar K) {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    χ.IsGamma ψ (χ.gamma ψ)
  epsilon_ne_zero (χ : LocalChar K) {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (s : ℂ) : χ.epsilon ψ s ≠ 0
  exists_test [MeasurableSpace K] [BorelSpace K] (χ : LocalChar K)
    (μ : Measure Kˣ) [μ.IsHaarMeasure] : ∃ f, χ.IsLTest μ f

namespace GammaLaw

variable [GammaLaw K]

lemma gamma_eq_of_isGamma {G : MerUnits} (h : χ.IsGamma ψ G) :
    χ.gamma ψ = G := by
  borelize K
  obtain ⟨f, ht⟩ := exists_test χ Measure.haar
  exact ht.gamma_eq h

lemma epsilon_scale [FourierInput K] (χ : LocalChar K) (hψ : ψ ≠ 1) (a : Kˣ) :
    χ.epsilon (ψ.scale a) = χ.scaleFactor a * χ.epsilon ψ := by
  borelize K
  obtain ⟨f, ht⟩ := exists_test χ Measure.haar
  exact (ht.scale hψ (isGamma χ hψ) a).2

lemma gamma_apply (χ : LocalChar K) (hψ : ψ ≠ 1) {s : ℂ}
    (hs : 0 < s.re + χ.exponent) :
    χ.gamma ψ s = χ.epsilon ψ s * χ⁻¹.L (1-s) / χ.L s := by
  rw [gamma_eq, div_apply _ (χ.L_ne_zero hs),
    mul_apply_left (epsilon_ne_zero χ hψ s), reflect_apply]

lemma gamma_ne_zero (χ : LocalChar K) (hψ : ψ ≠ 1) {s : ℂ}
    (hs : s.re + χ.exponent ∈ Set.Ioo 0 1) : χ.gamma ψ s ≠ 0 := by
  rw [gamma_apply χ hψ hs.1]
  exact div_ne_zero (mul_ne_zero (epsilon_ne_zero χ hψ s)
    (χ⁻¹.L_ne_zero ((dual_pos χ s).mpr hs.2))) (χ.L_ne_zero hs.1)

lemma coe_rootNumber (χ : LocalChar K) (hψ : ψ ≠ 1) :
    (χ.rootNumber ψ : ℂ) = χ.epsilon ψ (1/2) :=
  χ.coe_rootNumber_of_ne_zero _ (epsilon_ne_zero χ hψ _)

end GammaLaw
end OAI.NumberTheory.Langlands.LocalChar
