module

public import OAI.NumberTheory.Langlands.AutRealization
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WaveGeneral
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Spectrum transfer principle

A test set of forms suffices for comparing total wave energies if
it samples all irreducible unitary representations with automorphic
realizations: providing forms for some orthonormal basis and all
of their translates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open scoped ENNReal

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

/-- Our test set contains sampling forms for this realization. -/
def Samples (p : (G → ℂ) → Prop) {π : HilbRep G} (r : AutoRealization π) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ π) (v : ι → π.ASmooth),
    (∀ i, π.aVal (v i) = b i) ∧ ∀ i g, p (r.form (π.aρ g (v i)))

/-- Everywhere sampling. -/
def Sampling (p : (G → ℂ) → Prop) : Prop :=
  ∀ (π : HilbRep G), π.Unitary → π.Irred → π.Split →
    ∀ r : AutoRealization π, r.eval ≠ 0 → Samples p r

variable (F n)

/-- Test total energy comparisons on scalar coefficients. -/
def SpectrumTransfer : Prop :=
  ∀ {a a' : ℝ → G → ℂ} {p p' : ℝ} {C : ℝ≥0∞}, IsWave a → IsWave a' → C ≠ ⊤ →
    MassGap a a' p p' C → ∀ P, Sampling P →
    ∃ φ, P φ ∧ ScalarGap (scalarWave a φ) (scalarWave a' φ) p p' C

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
