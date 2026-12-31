module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WaveTotal
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Support

/-!
# Scalar wave obstacle

This file is the interface before specifying the "pure spectral" predicate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Filter MGL
open scoped ENNReal

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

local notation "G" => MGL n (Adele F)

/-- Predicate on (irreducible unitary class, vector tuple, scalar form). -/
abbrev SpectralPred : Type :=
  (σ : HilbDual G) → (∀ v, (σ.loc v).rep) → (G → ℂ) → Prop

variable {F n}

/-- No uniform scalar energy comparison. -/
def WaveObstacleFor (P : SpectralPred F n) : Prop :=
  ∀ {ψ : AddCharacter (Adele F)} {W : G → ℂ}, WaveInput ψ W →
    ∀ S : Finset (FinPlace F), ∀ᶠ b : ℝ in atTop, ∀ C : ℝ≥0∞, C ≠ ⊤ →
      ∃ r : WaveRow n S, ∃ σ x φ, P σ x φ ∧
        (∃ D : CuspSupport σ, D.Lifts x) ∧
        ScalarGap (scalarWave (r.a W) φ)
          (scalarWave (r.a' ψ W) (φ ∘ contragredient))
          (1 - 2*b) (1 + 2*b) C

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
