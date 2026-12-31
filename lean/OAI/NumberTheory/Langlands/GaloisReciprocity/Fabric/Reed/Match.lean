module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Stamp

/-!
# Matching the pattern to panel colength
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A)

open Filter

/-- Diagonal length bridge in its eventual form. -/
class Match : Prop where
  eventual_rank {X} (s : Motif T X) :
    ∀ᶠ w : NNReal in atTop, rk (r.pattern w s) = w * (duo T).mass X - (r.pan s).colen

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
