module

public import Mathlib.Algebra.Module.BigOperators

/-!
# Sequences for Padé calculations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

/-- Coefficient sequence supported through degree l and normalized. -/
def Low {S : Type} [Zero S] [One S] (q : ℕ → S) (l : ℕ) : Prop :=
  q 0 = 1 ∧ ∀ i > l, q i = 0

/-- Monomial coefficient sequence. -/
def spike {S : Type} [Zero S] [One S] (n k : ℕ) : S :=
  if k = n then 1 else 0

/-- Product coefficients. -/
def mix {S M : Type} [AddCommMonoid M] [SMul S M]
    (q : ℕ → S) (c : ℕ → M) (k : ℕ) : M :=
  ∑ i ∈ Finset.range (k+1), q (k-i) • c i

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
