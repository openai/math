module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stencil

/-!
# Bare edict

No awards. The price is just bare mass (short).

This is data: uses liberal declaration of all the single office's orders.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
variable {I : Type} {M : Machine I}

@[instance_reducible]
def bareHead (F : Face) : Heading Idle F where
  label x _ i := x i
  cone := Lab.orthant F
  eff _ := True
  live x _ := F.White x

@[instance_reducible]
def bareOffice (F : Face) (v : Viewer M) : Office M Idle where
  toViewer := v
  duo := {
    zone := fun x _ => F.White x
    cut := fun _ k => if k then Plate.push ⊤ v.lamp.τ else ⊤
  }

@[instance_reducible]
def bare (w : Wharf M) (v : Viewer M) : Edict M Idle w.st.F where
  toWharf := w
  toOrders := (bareOffice w.st.F v).orders w.st w.st.Open (bareHead w.st.F)
  head := bareHead w.st.F

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
