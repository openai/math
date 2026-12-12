module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic

/-!
# Rational kernel property

Paper 1 thm:D, consequence in the constant case. Each Galois operator respects
the rational-Betti kernel relations with de Rham coefficients in the base field.
-/

@[expose] public section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence

open Groups MumfordTate

/-- Kernel property (consequence in the constant case). -/
def Groups.RSys.KernelLemma {K : IntermediateField ℚ ℂ}
    {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n) : Prop :=
  ∀ (f v : n → ℂ),
    IsRationalPoint K f →
    IsRationalPoint ℚ v →
    f ⬝ᵥ (X.P.val *ᵥ v) = 0 →
    ∀ ℓ σ, f ⬝ᵥ (X.P.val *ᵥ ((X.rho ℓ σ).val *ᵥ v)) = 0

def MumfordTate.D.AllKernel (geo : GeoPred) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] ⦃n⦄ [DecidableEq n] [Fintype n]
    (X : Sys K n), geo K X → X.KernelLemma

end OAI.NumberTheory.Transcendence
