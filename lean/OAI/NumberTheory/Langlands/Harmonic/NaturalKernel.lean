module

public import OAI.NumberTheory.Langlands.Harmonic.Kernel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.DivPull

/-!
# Transverse pullback law for degree-two kernels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open LinearAlgebra.Langlands

open CategoryTheory FundamentalCurve HeckeLFunctions CompactlySupported

/-- Kernel representatives are functorial for permitted substitutions, with
the explicit divisor pullback (`G.DivPull` gives formula hypotheses). -/
class NaturalKernel (G : Ground) (H : Harmonic G.K) (d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ) : Prop where
  kernelPull {P Q : Permission G.Z} (f : P ⟶ Q) :
    H.KernelPull d f (Complexif.map (G.divPull f))

variable (G : Ground) (H : Harmonic G.K) (d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ)
  [H.NaturalKernel G d]

lemma natural_kernel {P Q : Permission G.Z} (f : P ⟶ Q) :
    H.KernelPull d f (Complexif.map (G.divPull f)) :=
  NaturalKernel.kernelPull f

end OAI.NumberTheory.Langlands.Harmonic
