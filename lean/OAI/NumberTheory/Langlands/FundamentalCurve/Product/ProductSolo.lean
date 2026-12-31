module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.Concerto
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.ProductInput

/-! Interface theorem for FC §70 and §71. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product
open scoped CompactlySupported
attribute [local instance low] InnerProductSpace.complexToReal
open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift

variable {k : Type} [Field k] [Points k]
  {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {D : Display k} {S : Deck D G.Z}
  {U : Setup D (Div G)} {H : Harmonic G.K}
  {l : U.Leaf H} {deg : Div G →ₗ[ℝ] ℝ}

/-- There is a nonzero finite-dimensional invariant subspace. -/
def HasVoice (G : Ground) (H : Harmonic G.K) : Prop :=
  ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ Nontrivial V ∧ H.Stable V

variable (G S l deg)

/-- The input to the equivariant section, pairing, and class theorems.
We will generally also assume `[HaveOmega k] [IsSite D]`. -/
structure Solo : Prop extends l.Concerto G S deg where
  unit : ∃ p, deg p = 1 ∧ ∀ z, translate G z p = p
  voice : HasVoice G H

end OAI.NumberTheory.Langlands.FundamentalCurve.Product
