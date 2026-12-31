module

public import Mathlib.Data.Finset.Basic

/-!
# Consistent cuts on subwords
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ordinary

variable {C : Finset ℕ → Type*} [∀ w, LE (C w)] [∀ w, Top (C w)]

/-- Dual cuts compatible on ordinary subwords. We require the empty cut to be full;
`prod` is needed only on disjoint nonempty words. -/
structure Consistent (prod : ∀ a b, C a → C b → C (a ∪ b))
    (used : Set (Finset ℕ)) (L : ∀ w, C w) : Prop where
  empty : L ∅ = ⊤
  sub (a b) : a ∪ b ∈ used → Disjoint a b → a.Nonempty → b.Nonempty →
    L (a ∪ b) ≤ prod a b (L a) (L b)

end OAI.NumberTheory.Langlands.LatticeModifications.Ordinary
