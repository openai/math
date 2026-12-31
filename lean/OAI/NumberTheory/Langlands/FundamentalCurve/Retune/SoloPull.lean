module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Down
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Rotate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.ProductSolo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.PositionDeck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Orders

/-! Interface for the comparison of unary metrics. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

open HeckeLFunctions Lift Product
attribute [local instance low] InnerProductSpace.complexToReal

variable [Points k] [Points l] {e : Retag k l} {neg : Bool}

/-- Pullback of any Solo with the same degrees; on forms the given
change-of-field map (also applying J on parameters for a sign change). -/
def SoloPull (v : Voice e neg) : Prop :=
  ∀ {D : Display l} [IsSite D] {G : Ground} [ContinuousConstSMul G.Z G.Pt]
    {S : Deck D G.Z} {U : Setup D (Div G)} {H : Harmonic G.K}
    {b : U.Leaf H} {deg},
  Solo G S b deg →
    ∃ a : (e.setup U).Leaf H, Solo G (e.deck S) a deg ∧
      ∀ x, a.forms x = v.down U.family (b.forms (rotate neg H.quat x))

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
