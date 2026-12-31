module

public import OAI.NumberTheory.Langlands.Transverse.Tails
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat

/-!
# Tails available in arithmetic bases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

class BaseTailsAPI : Prop where
  tails (B : Base) [B.Valid] [B.R.NeutralTensor] : Tails (len B.R.N)

end OAI.NumberTheory.Langlands.Transverse
