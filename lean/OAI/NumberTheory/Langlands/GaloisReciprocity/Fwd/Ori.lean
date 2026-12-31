module

public import Mathlib.Basic.Logic.Basic

/-!
# Low/high vocabulary in P8 forward

Positive orientation is hot read (`low`); negative is cold hide (`high`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

inductive Ori where
  | low
  | high
  deriving DecidableEq

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
