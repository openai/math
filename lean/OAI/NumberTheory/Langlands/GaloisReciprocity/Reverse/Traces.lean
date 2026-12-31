module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Four
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.NumberField.Basic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Four.Biquad

/-!
# Paper 8

Reverse traces lemma, and four-group obstruction, in their ℓ-adic Galois setting.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse

variable {F : Type} [Field F] (ℓ : ℕ) [Fact ℓ.Prime]

/-- Lemma reverse-traces, slightly stronger (any field F, any topological group
quotient Γ of the absolute Galois group, any dense D, L needn't be finite). -/
theorem reverse_traces
    (L : IntermediateField ℚ_[ℓ] (AlgClosure ℚ_[ℓ]))
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (p : AbsGal F →* Γ) (hp : Topology.IsQuotientMap p)
    {f : AbsGal F → L} (c : Continuous f) (central : ∀ x y, f (x * y) = f (y * x))
    (f' : Γ → L) (factor : f = f' ∘ p) (fin : FiniteTranslates f)
    (n : ℕ) {D : Set Γ} (dense : Dense D)
    (local_condition : ∀ g ∈ D, Powers n (algebraMap L (AlgClosure ℚ_[ℓ]) ∘ f') g) :
    Recovered (AlgClosure ℚ_[ℓ]) f' (Module.finrank L (translateSpan f)) :=
  reverse_quotient p hp f' factor fin central (continuous_subtype_val.comp c)
    n dense local_condition

variable (F) [NumberField F]

/-- Example reverse-four. The power-sums condition does not suffice, even on all
elements and in translation rank n² (here n = 2). -/
theorem reverse_four :
    ∃ p : AbsGal F →* Four.Klein,
      Continuous p ∧ Function.Surjective p ∧
      Four.Fractional ℚ_[ℓ] p ∧ Four.Fractional (AlgClosure ℚ_[ℓ]) p := by
  obtain ⟨p, c, s⟩ := Four.biquad F
  exact ⟨p, c, s, Four.fractional _ p s c, Four.fractional _ p s c⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse
