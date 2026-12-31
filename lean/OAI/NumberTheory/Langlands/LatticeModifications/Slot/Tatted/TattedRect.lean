module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Tatted
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.QuiltOp
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.QuiltRect
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Relay
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectApprox

/-!
# Tatting yields rectangular approximation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open Pair
open scoped Ac

variable {N : Ac} [Tensor N] {S : WireSys N} {X Y : N}

theorem Tatted.emb {R : WireSys N} (e : S.Emb R)
    {x : S.pred (X ⊗ₒ Y)} (h : Tatted x) : Tatted (e x) := by
  induction h with
  | swatch h => exact .swatch (h.emb _)
  | quilted h => exact .quilted (h.emb _)
  | inf _ _ i j => rw [e.app_inf]; exact .inf i j
  | sup _ _ i j => rw [e.app_sup]; exact .sup i j

theorem Tatted.toOp {x : S.pred (X ⊗ₒ Y)} (h : Tatted x) :
    Tatted (X := X.op) (Y := Y.op) (S.toOp (X ⊗ₒ Y) x) := by
  induction h with
  | swatch h => exact .swatch h.toOp
  | quilted h => exact .quilted h.toOp
  | inf _ _ i j => rw [S.toOp_inf]; exact .sup i j
  | sup _ _ i j => rw [S.toOp_sup]; exact .inf i j

variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]

theorem Tatted.rectApprox [AllLengths C] (F : TFun N C)
    {x : F.wireSys.pred (X ⊗ₒ Y)} (h : Tatted x) :
    RectApprox ((F.mul X Y).hom.pull x) 0 := by
  rw [IsoA.pull_eq_push]
  change RectApprox (unpress F x) 0
  induction h with
  | swatch h => exact (h.rect_unpress F).approx
  | quilted h =>
    have := h.rectApprox F
    rw [IsoA.pull_eq_push] at this
    exact this
  | inf _ _ i j => rw [unpress_inf]; simpa using i.inf j
  | sup _ _ i j => rw [unpress_sup]; simpa using i.sup j

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
