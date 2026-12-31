module

public import OAI.NumberTheory.Langlands.Tensor.Format.IsBox.Box
public import OAI.NumberTheory.Langlands.Tensor.Price
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Scored tensor prices

See Paper I “Scores on basis vectors”. The price with
valid scores equals a supremum over powers and sectors of local-letter
histograms. We define via a supremum over (possibly larger) *local
boxes*, and prove equivalence.

No price axioms or score validity are needed for this definition;
see `ScoresAPI` for meaningful properties.
-/

noncomputable section

@[expose] public section
namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X K α : Type} [Field K]

/-- Lower bounds witnessed on powered local boxes. -/
def boxRates (p : Price X K) [Finite α] (A : Format X α) (t : α → K)
    (σ : α → ℝ) : Set (WithBot ℝ) :=
  {b | ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (P : Set (ι → α))
         (s : ℝ),
     (Format.pi (fun _ : ι => A)).IsBox P ∧
     (∀ j ∈ P, s ≤ ∑ᶠ i, σ (j i)) ∧
     (↑(Nat.card ι) : WithBot ℝ) * b ≤
       p.eval (Format.pi fun _ : ι => A) (P.indicator fun j => ∏ᶠ i, t (j i)) + s}

/-- Price with total score `σ` per entry. The intended scores satisfy
`Format.LocalSum`. -/
def score (p : Price X K) [Finite α] (A : Format X α) (t : α → K)
    (σ : α → ℝ) : WithBot ℝ :=
  sSup (p.boxRates A t σ)

end OAI.NumberTheory.Langlands.Tensor.Price
