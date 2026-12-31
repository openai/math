module

public import OAI.NumberTheory.Langlands.LocalChar.ArchTest
public import OAI.NumberTheory.Langlands.LocalChar.ZetaTest
public import OAI.NumberTheory.Langlands.StdCharacter
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import OAI.NumberTheory.Langlands.LocalChar.HarmonicFourier

/-!
# Tate gamma factors in the archimedean case
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open Complex _root_.MeasureTheory
open scoped FourierTransform RealInnerProductSpace SchwartzMap Real ComplexConjugate

/-- Standard character Fourier transform on an archimedean field, reduced to
Euclidean Fourier transform via the chosen embedding. -/
class ArchInput (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] : Prop where
  nontrivial : stdCharacter K ≠ 1
  exists_scale {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    ∃ a : Kˣ, ψ = (stdCharacter K).scale a
  real [MeasurableSpace K] [BorelSpace K] (h : absDegree K = 1) :
    ∃ e : K ≃ₜ+ ℝ, (∀ x, archEmb K x = e x) ∧
      ∀ (f : 𝓢(ℝ, ℂ)) y, (stdCharacter K).fourier (f ∘ e) y = 𝓕 f (-e y)
  complex [MeasurableSpace K] [BorelSpace K] (h : absDegree K = 2) :
    ∃ e : K ≃ₜ+ ℂ, (∀ x, archEmb K x = e x) ∧
      ∀ (f : 𝓢(ℂ, ℂ)) y, (stdCharacter K).fourier (f ∘ e) y =
        2 * 𝓕 f ((-2:ℝ) • conj (e y))

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

omit [LocalFld K] [IsArch K] in
private lemma sb_double {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : 𝓢(E, ℂ)) (e : K ≃ₜ+ E) :
    IsLocalSB (fun x ↦ 2 * (f ∘ e) x) := by
  have : IsLocalSB (fun x ↦ 2 * f x) :=
    isLocalSB_iff_of_real.mpr ⟨(2 : ℂ) • f, rfl⟩
  exact this.comp e

section Fourier

variable [MeasurableSpace K] [BorelSpace K]

omit [IsArch K] in
private lemma fourier_double (ψ : AddCharacter K) (f : K → ℂ) (y : K) :
    ψ.fourier (fun x ↦ 2 * f x) y = 2 * ψ.fourier f y := by
  unfold AddCharacter.fourier AddCharacter.fourierWith
  rw [← integral_const_mul]
  congr 1; funext x; ring

variable [ArchInput K] (χ : LocalChar K)

private lemma arch_real (h : absDegree K = 1) :
    IsLocalSB χ.archTest ∧
      (stdCharacter K).fourier χ.archTest =
        fun x ↦ I^χ.weight.natAbs * χ⁻¹.archTest x := by
  obtain ⟨e, he, hF⟩ := ArchInput.real h
  have hm : χ.weight.natAbs ≤ 1 := by have := χ.weight_of_real h; omega
  obtain ⟨f, hf, hft⟩ := harmonic_fourier zero_lt_one
    (l := fun x : ℝ ↦ x) (u := 1) (v := 0) (c := 0) (by simp)
    (Or.inl hm)
  have hn (x) : ‖e x‖ = ‖x‖ := by rw [← norm_archEmb x, he, norm_real]
  have hf' : χ.archTest = fun x ↦ 2 * (f ∘ e) x := by
    funext x
    simp [archTest, hf, h, he, harmonic_real, hn]
  rw [hf']
  refine ⟨sb_double f e, ?_⟩
  funext x
  rw [fourier_double, hF, ← neg_one_smul ℝ, hft]
  simp [hn, archTest, he, harmonic_real, h, mul_pow]
  ring

private lemma harmonic_complex (m : ℤ) :
    ∃ (l : ℂ → ℂ) (c : ℂ),
      (∀ x, l x = ⟪x,1⟫ + c * ⟪x,I⟫) ∧ l 1 + c * l I = 0 ∧
      (∀ z, l z ^ m.natAbs = harmonic m z) ∧
      ∀ z, l (conj z)^m.natAbs = harmonic (-m) z := by
  by_cases h : 0 ≤ m
  · refine ⟨conj, -I, fun x ↦ ?_, by simp, ?_, ?_⟩
    · apply Complex.ext <;> simp
    · simp [harmonic, h]
    · intro z; rw [harmonic_neg]; simp [harmonic, h]
  · refine ⟨id, I, fun x ↦ ?_, by simp, ?_, ?_⟩
    · apply Complex.ext <;> simp
    · simp [harmonic, h]
    · intro z; rw [harmonic_neg]; simp [harmonic, h]

private lemma arch_complex (h : absDegree K = 2) :
    IsLocalSB χ.archTest ∧
      (stdCharacter K).fourier χ.archTest =
        fun x ↦ I^χ.weight.natAbs * χ⁻¹.archTest x := by
  obtain ⟨e, he, hF⟩ := ArchInput.complex h
  obtain ⟨l, c, hl, hl', hl₁, hl₂⟩ := harmonic_complex χ.weight
  obtain ⟨f, hf, hft⟩ := harmonic_fourier (m := χ.weight.natAbs) zero_lt_two
    hl (Or.inr hl')
  have hn (x) : ‖e x‖ = ‖x‖ := by rw [← norm_archEmb x, he]
  have hf' : χ.archTest = fun x ↦ 2 * (f ∘ e) x := by
    funext x
    simp [archTest, hf, h, he, hn, hl₁]
  rw [hf']
  refine ⟨sb_double f e, ?_⟩
  funext x
  rw [fourier_double, hF, hft, mul_pow I, hl₂]
  norm_num [hn, archTest, he, weight_inv, h, Complex.finrank_real_complex]
  ring

private lemma arch_case :
    IsLocalSB χ.archTest ∧
      (stdCharacter K).fourier χ.archTest =
        fun x ↦ I^χ.weight.natAbs * χ⁻¹.archTest x := by
  rcases absDegree_arch K with h|h
  · exact arch_real χ h
  · exact arch_complex χ h

lemma isLTest_arch : χ.IsLTest (mulHaar K) χ.archTest :=
  ⟨(arch_case χ).1, fun _ hs ↦ χ.zeta_archTest hs⟩

end Fourier

variable [FourierInput K] [ArchInput K]

lemma epsilon_arch (χ : LocalChar K) :
    χ.IsGamma (stdCharacter K) (χ.gamma (stdCharacter K)) ∧
      χ.epsilon (stdCharacter K) =
        MerUnits.const (Units.mk0 I I_ne_zero ^ χ.weight.natAbs) := by
  borelize K
  apply χ.isLTest_arch.epsilon_eq ArchInput.nontrivial
  intro s hs
  rw [(arch_case χ).2, zeta_const_mul, zeta_archTest _ ((dual_pos _ _).mpr hs.2),
    MerUnits.const_apply, Units.val_pow_eq_pow_val, Units.val_mk0]

private lemma arch_all (χ : LocalChar K) {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    χ.IsGamma ψ (χ.gamma ψ) ∧ ∀ s, χ.epsilon ψ s ≠ 0 := by
  obtain ⟨a, rfl⟩ := ArchInput.exists_scale hψ
  borelize K
  obtain ⟨h, e⟩ := χ.isLTest_arch.scale ArchInput.nontrivial (epsilon_arch χ).1 a
  refine ⟨h, fun s ↦ ?_⟩
  rw [e, (epsilon_arch χ).2, MerUnits.mul_apply_left (scaleFactor_ne_zero _ _ _),
    MerUnits.const_apply]
  exact mul_ne_zero (scaleFactor_ne_zero _ _ _) (Units.ne_zero _)

lemma gammaLaw_arch : GammaLaw K where
  isGamma χ _ hψ := (arch_all χ hψ).1
  epsilon_ne_zero χ _ hψ := (arch_all χ hψ).2
  exists_test χ μ _ := χ.isLTest_arch.change_measure μ

end OAI.NumberTheory.Langlands.LocalChar
