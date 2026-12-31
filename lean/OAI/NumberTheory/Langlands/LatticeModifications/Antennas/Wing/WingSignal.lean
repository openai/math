module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Wing
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal

/-! # Wing as signal with full target -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission

namespace Wing

variable {G H : Graph} (W : Wing G H)
variable {C : Type} [SmallCategory C] {X : G.Rep C} {Y : H.Rep C}

abbrev signal : Signal W.core H where
  v := W.right
  paths _ := Unit
  num e _ := W.tip e
  den e _ := some (W.peg e)

theorem full : W.signal.Full := fun _ => ⟨()⟩

variable {W}

def Carries.carry (c : W.Carries X Y) :
    W.signal.Carry (X.pre W.left) Y where
  iso := c.iso
  isIso e _ := c.isIso e
  commute e _ := c.commute e

end Wing

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
