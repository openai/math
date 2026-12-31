module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.TraceLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Deck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.DivPull
public import OAI.NumberTheory.Langlands.Harmonic.Basic

/-! Paper 2 equivariant pairing on a unary display. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
open CategoryTheory FundamentalCurve Sites Forms
open scoped CompactlySupported

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] [Points k]
  (G : Ground) [ContinuousConstSMul G.Z G.Pt]
  {D : Display k} (S : Deck D G.Z)
  {U : Setup D C_c(G.Pt, ℝ)} {H : Harmonic G.K}
  (l : U.Leaf H) (deg : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ)

/-- Input to pairing on the display and on its deck quotients.
It packages:
* orders and decorations supporting the intrinsic lift problem
* harmonic identification including topology
* action and equivariance of forms and lifts
* pairing criterion before taking invariants.
-/
structure Concerto : Prop where
  good : U.Good
  unary : l.Unary
  ready : ∃ X, l.Ready X
  trace : l.TraceLaw deg
  compare (z) : U.Compare U (S.move z) (G.turn z)
  moves (z) : l.Transports l (compare z) ((H.pull z).restrictScalars ℝ)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
