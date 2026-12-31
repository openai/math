module

public import OAI.NumberTheory.Langlands.BiproDefs
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Button

/-! # Packing one row of buttons -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
variable {X B : D} {K J : Type}


structure Console (X : D) (M : J → Layout B) where
  item (j : J) : Button X (M j)

namespace Console
variable [Fintype J] {M : J → Layout B} (c : Console X M)

abbrev ports := Bool ⊕ Σ j, (c.item j).c.S

@[instance_reducible]
def wire : c.ports → D :=
  Sum.elim (fun _ => X) (fun e => (c.item e.1).c.Z e.2)

abbrev Y (j) := (c.item j).c.Y

abbrev host := bipro c.wire
abbrev trunk := bipro c.Y
abbrev p : Mor c.host X := bipro.proj c.wire (.inl false)
abbrev q : Mor c.host X := bipro.proj c.wire (.inl true)
abbrev w (j) (i) : Mor c.host ((c.item j).c.Z i) :=
  bipro.proj c.wire (.inr ⟨j,i⟩)

def pair : Mor (c.host ⊗ₒ B) (bip (X ⊗ₒ B) (X ⊗ₒ B)) :=
  bip.lift (c.p ▷ₐ B) (c.q ▷ₐ B)

/-- Right trunk. -/
abbrev eave (M : J → Layout B) := bipro (fun j => (M j).D)

end Console
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
