module

public import OAI.NumberTheory.Langlands.AddCharacter.LocalFourier
public import OAI.MeasureTheory.Langlands.MatMeasure
public import OAI.NumberTheory.Langlands.Arch.Gauss

/-!
# Fourier transforms on archimedean tests

Bundled continuous linear operators, chosen to agree with the integral
definition if possible.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open _root_.MeasureTheory
open scoped SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [MeasurableSpace K] [BorelSpace K]

/-- Fourier transform on matrices, with the entrywise dot product. -/
@[expose] def AddCharacter.fourierMat (ψ : AddCharacter K)
    (f : Matrix ι κ K → ℂ) (y : Matrix ι κ K) : ℂ :=
  ∫ x : Matrix ι κ K, (ψ (∑ i, x i ⬝ᵥ y i) : ℂ) * f x ∂(matMeasure ι κ ψ.haar)

namespace Arch

variable [IsArch K] (ψ : AddCharacter K)

/-- Positive Fourier transform on vectors (for nontrivial `ψ`). -/
def vecFT : 𝓢(ι → K, ℂ) →L[ℂ] 𝓢(ι → K, ℂ) :=
  Classical.epsilon fun L => ∀ f, ⇑(L f) = ψ.fourierVec f

/-- Positive Fourier transform on matrices (for nontrivial `ψ`). -/
def matFT : 𝓢(Matrix ι κ K, ℂ) →L[ℂ] 𝓢(Matrix ι κ K, ℂ) :=
  Classical.epsilon fun L => ∀ f, ⇑(L f) = ψ.fourierMat f

lemma vecFT_of_exists
    (h : ∃ L : 𝓢(ι → K, ℂ) →L[ℂ] 𝓢(ι → K, ℂ), ∀ f, ⇑(L f) = ψ.fourierVec f) :
    ∀ f : 𝓢(ι → K, ℂ), ⇑(vecFT ψ f) = ψ.fourierVec f :=
  Classical.epsilon_spec h

lemma matFT_of_exists
    (h : ∃ L : 𝓢(Matrix ι κ K, ℂ) →L[ℂ] 𝓢(Matrix ι κ K, ℂ), ∀ f, ⇑(L f) = ψ.fourierMat f) :
    ∀ f : 𝓢(Matrix ι κ K, ℂ), ⇑(matFT ψ f) = ψ.fourierMat f :=
  Classical.epsilon_spec h

end Arch
end OAI.NumberTheory.Langlands
