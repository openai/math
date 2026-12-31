module

public import OAI.NumberTheory.Langlands.LocalChar.LocalTheory
import OAI.NumberTheory.Langlands.AddCharacter.FourierInversion
import OAI.NumberTheory.Langlands.HaarArch
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.AddCharacter.Scale
import OAI.NumberTheory.Langlands.LocalScale
import OAI.NumberTheory.Langlands.MulHaarAdd
import OAI.NumberTheory.Langlands.IsLocalSB.SB

/-!
# Discharging local Fourier inputs
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open _root_.MeasureTheory
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate FourierTransform

private theorem onReal (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    (stdCharacter ℝ).fourier f y = 𝓕 f (-y) := by
  simp [SchwartzMap.fourier_coe, Real.fourier_eq, AddCharacter.fourier,
    AddCharacter.fourierWith, haar_stdCharacter_real, stdCharacter_real, mul_comm y]
  rfl

private theorem onComplex (f : 𝓢(ℂ, ℂ)) (y : ℂ) :
    (stdCharacter ℂ).fourier f y = 2 * 𝓕 f ((-2:ℝ) • conj y) := by
  have h (x : ℂ) : -⟪x, (-2 : ℝ) • conj y⟫ = 2 * (x * y).re := by
    rw [real_inner_smul_right, real_inner_comm, real_inner_eq_re_inner ℂ]
    simp
  simp only [SchwartzMap.fourier_coe, Real.fourier_eq, h, AddCharacter.fourier,
    AddCharacter.fourierWith, stdCharacter_complex, haar_stdCharacter_complex,
    integral_smul_nnreal_measure]
  norm_num [NNReal.smul_def]
  rfl

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

private theorem archInputs [IsArch K] : ArchInput K where
  nontrivial := stdCharacter_ne_one K
  exists_scale hψ :=
    (AddCharacter.exists_unit_scale (stdCharacter_ne_one K) hψ).imp fun _ h => h.symm
  real h := by
    let d := RingEquiv.ofBijective (realHom K)
      ⟨(realHom K).injective, surjective_realHom h⟩
    have hc : Isometry d := isometry_realHom K
    have he : Continuous d.symm := (IsometryEquiv.symm ⟨d.toEquiv, hc⟩).continuous
    refine ⟨⟨d.symm.toAddEquiv, he, hc.continuous⟩, ?_, fun f y =>
      (AddCharacter.iso_fourier _ he (stdCharacter_iso he) (stdCharacter_ne_one K)
        f y).symm.trans (onReal f _)⟩
    intro x
    exact ((congrArg (archEmb K) (d.apply_symm_apply x)).symm.trans
      (archEmb_realHom K (d.symm x)))
  complex h :=
    let e := archEmbEquiv h
    have he : Continuous e := continuous_archEmb K
    ⟨⟨e.toAddEquiv, he, (isometry_archEmbEquiv_symm h).continuous⟩,
      fun _ => rfl, fun f y =>
       (AddCharacter.iso_fourier _ he (stdCharacter_iso he) (stdCharacter_ne_one K)
         f y).symm.trans (onComplex f _)⟩

private theorem fourierInputs : FourierInput K where
  exists_character := ⟨_, stdCharacter_ne_one K⟩
  const_mul hf a := hf.smul a
  conjugate hf := by
    rcases hf with ⟨h, w⟩ | ⟨n, e, g, rfl⟩
    · exact Or.inl ⟨h.comp _, w.comp_left (map_zero _)⟩
    · exact Or.inr ⟨n, e, SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap g, rfl⟩
  density ν _ μ _ := by
    obtain ⟨c, _, hc⟩ := exists_addHaar_eq_smul ν μ (fun x => addHaar_map_mul ν x.ne_zero)
    refine ⟨c, fun f hf => ?_⟩
    rw [hc, integral_smul_nnreal_measure,
      integral_map (by fun_prop) hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul (by fun_prop)]
    simp [NNReal.smul_def, Complex.real_smul, mul_comm]
  selfDual hψ := AddCharacter.selfDual_haar hψ
  transform hψ _ hf := AddCharacter.fourier_sb hψ hf
  scale hψ a f y := by rw [AddCharacter.scale_fourier hψ]; simp

public theorem localInputs : LocalInputs where
  fourier _ := fourierInputs
  arch _ := archInputs
  iso he _ _ hψ h f := funext fun y =>
    (AddCharacter.iso_fourier _ he (fun x => (hψ x).symm) h f y).symm

end OAI.NumberTheory.Langlands.LocalChar
