module

public import OAI.NumberTheory.Langlands.MonoidalStructure
public import OAI.NumberTheory.Langlands.LatticeModifications.Cart
public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp

/-! # Coefficients eligible for Piccolo at annual lamps -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Cart

variable {I : Type} {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {B : I → Bench} (k : Cart B N)

def Sings (p : ∀ i, PIT.Lamp (B i)) : Prop :=
  ∀ i, ∃ m : (k.take i).Monoidal, (p i).eye.active.Rote m.promote

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Cart
