module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import OAI.NumberTheory.Langlands.AddCharacter.LocalFourier
public import OAI.NumberTheory.Langlands.StdCharacter
public import OAI.NumberTheory.Langlands.LocalFieldReal
import OAI.NumberTheory.Langlands.AddCharacter.FourierArch
import OAI.NumberTheory.Langlands.AdeleFourierBasic
import OAI.NumberTheory.Langlands.StdCharacterLocal
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.RingTheory.Complex

/-!
# Explicit archimedean self-dual Haar measures
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped SchwartzMap NNReal ENNReal

namespace OAI.NumberTheory.Langlands

open scoped FourierTransform RealInnerProductSpace ComplexConjugate

private theorem integral_inverse {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℂ} (hf : IsLocalSB f) : ∫ y, 𝓕⁻ f y = f 0 := by
  obtain ⟨g, rfl⟩ := isLocalSB_iff_of_real.mp hf
  have h : 𝓕 (𝓕⁻ g) 0 = g 0 := by rw [FourierTransform.fourier_fourierInv_eq]
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourier_eq] at h
  simpa [AddChar.map_zero_eq_one] using h

theorem haar_stdCharacter_real : (stdCharacter ℝ).haar = volume := by
  obtain ⟨f, hf, h0⟩ := exists_isLocalSB (0 : ℝ)
  symm
  refine (AddCharacter.selfDual_arch (stdCharacter_ne_one ℝ)).eq_of_test hf
    (x := 0) (by simp [h0]) ?_
  have ht : (stdCharacter ℝ).fourierWith volume f = 𝓕⁻ f := by
    funext y
    simp [AddCharacter.fourierWith, stdCharacter_real, Real.fourierInv_eq,
      Circle.smul_def, mul_comm y]
  rw [ht, AddCharacter.fourierWith_zero, integral_inverse hf, neg_zero]

theorem stdCharacter_complex (x : ℂ) :
    stdCharacter ℂ x = Real.fourierChar (2 * x.re) := by
  rw [stdCharacter_arch, Algebra.trace_complex_apply]

theorem haar_stdCharacter_complex :
    (stdCharacter ℂ).haar = (2 : ℝ≥0) • volume := by
  have : ((2 : ℝ≥0) • (volume : Measure ℂ)).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul volume (c := ((2 : ℝ≥0) : ℝ≥0∞)) (by norm_num) (by simp)
  obtain ⟨f, hf, h0⟩ := exists_isLocalSB (0 : ℂ)
  symm
  refine (AddCharacter.selfDual_arch (stdCharacter_ne_one ℂ)).eq_of_test hf
    (x := 0) (by simp [h0]) ?_
  have ht : (stdCharacter ℂ).fourierWith volume f =
      fun y => 𝓕⁻ f ((2 : ℝ) • Complex.conjLIE y) := by
    have h (x y : ℂ) : ⟪x, (2 : ℝ) • Complex.conjLIE y⟫ = 2 * (x * y).re := by
      rw [real_inner_smul_right, real_inner_comm, real_inner_eq_re_inner ℂ]
      simp
    funext y
    simp only [AddCharacter.fourierWith, stdCharacter_complex, Real.fourierInv_eq, h]
    rfl
  rw [AddCharacter.fourierWith_twice_smul, AddCharacter.fourierWith_zero, ht,
    Complex.conjLIE.measurePreserving.integral_comp
      Complex.conjLIE.toHomeomorph.measurableEmbedding (fun y => 𝓕⁻ f ((2 : ℝ) • y)),
    Measure.integral_comp_smul, integral_inverse hf, neg_zero, h0]
  norm_num [Complex.real_smul, ← absDegree_eq_real_finrank, absDegree_complex]

end OAI.NumberTheory.Langlands
