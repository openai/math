module

public import OAI.NumberTheory.Langlands.Shape

/-!
# Nonempty word shapes

For Spindle replicas, do *not* allow empty products: empirical stability
is proved in contexts having at least one slot.

-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac

/-- A nonempty tree; no unit constructor. -/
inductive Tree where
| leaf
| pair (l r : Tree)

namespace Tree

@[instance_reducible]
def shape : Tree → Shape
  | .leaf => .leaf
  | .pair l r => .pair l.shape r.shape

abbrev pos (w : Tree) := w.shape.pos

instance (w : Tree) : Nonempty w.pos := by
  induction w with
  | leaf => exact ⟨()⟩
  | pair l r h => exact h.map Sum.inl

variable {C : Ac} [Tensor C]

/-- Tensor word, repeating the same object. -/
abbrev eval (w : Tree) (X : C) := w.shape.eval (fun _ => X)

end Tree

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
