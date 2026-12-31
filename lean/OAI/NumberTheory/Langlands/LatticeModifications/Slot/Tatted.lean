module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Swatch

/-!
# Lattice combinations of swatches and quilts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open scoped Ac
variable {N : Ac} [Tensor N] {S : WireSys N} {X Y : N}

inductive Tatted : S.pred (X ⊗ₒ Y) → Prop
  | swatch {x} : Swatch x → Tatted x
  | quilted {x} : Quilted x → Tatted x
  | inf {x y} : Tatted x → Tatted y → Tatted (x ⊓ y)
  | sup {x y} : Tatted x → Tatted y → Tatted (x ⊔ y)

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
