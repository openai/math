module

public import OAI.NumberTheory.Transcendence.Eff.NumberFieldDefs
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Interface: Effective elimination
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

/-- Vanishing ideal over a subfield. -/
def vanIdeal (K : IntermediateField ℚ ℂ) {ι : Type} (s : Set (ι → ℂ)) :
    Ideal (MvPolynomial ι K) :=
  ⨅ x ∈ s, RingHom.ker (MvPolynomial.aeval x)

theorem mem_vanIdeal {K : IntermediateField ℚ ℂ} {ι : Type} {s : Set (ι → ℂ)}
    {p : MvPolynomial ι K} :
    p ∈ vanIdeal K s ↔ ∀ x ∈ s, MvPolynomial.aeval x p = 0 := by
  simp [vanIdeal]

/-- Task: find equations generating the vanishing ideal. -/
def vanGens (K : IntermediateField ℚ ℂ) {ι : Type} [ERep ι] (s : Set (ι → ℂ)) : ETask :=
  FIND ps : List (MvPolynomial ι K),
    Ideal.span {p | p ∈ ps} = vanIdeal K s

class Eliminate : Prop where
  can : Can (ALL (K : IntermediateField ℚ ℂ) (ι κ : Type) [Fintype ι] [Fintype κ]
      [ERep ι] [ERep κ],
    coeffData K ⟶ₑ finData ι ⟶ₑ finData κ ⟶ₑ
    INPUT (ps : List (MvPolynomial κ qbar)) (f : ι → κ),
    vanGens K ((fun x => x ∘ f) '' {x : κ → ℂ | ∀ p ∈ ps, MvPolynomial.aeval x p = 0}))

end OAI.NumberTheory.Transcendence.Effective
