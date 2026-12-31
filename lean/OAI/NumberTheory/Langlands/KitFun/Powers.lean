module

public import OAI.NumberTheory.Langlands.KitFun.Functor
public import OAI.NumberTheory.Langlands.LabelFinite

/-!
# Finite powers as a label functor
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.KitFun

open Lab

/-- Repeat an alphabet indexed by `I`. -/
def power (I : Type) [Finite I] : KitFun finiteKit finiteKit where
  obj A := .ofFinite (I → A)
  map f := ⟨fun x i => f (x i), trivial⟩
  pairMap _ _ := ⟨fun x i => (x.1 i, x.2 i), trivial⟩
  Coord := I
  read i x := x i
  read_map _ _ _ := rfl
  read_pairMap _ _ := rfl
  read_ext h := funext h

end OAI.NumberTheory.Langlands.KitFun
