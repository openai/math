module
public import OAI.NumberTheory.Langlands.UFrame.BasinRim
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirBottle
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! The Bottle mine, with support-moving prefix. -/
public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac
variable {I : Type} (U : UFrame I) (P : I → Cloud)
  [Serre.Available.{0}] [Brew]
  (m : ∀ i, (P i).S.Move)
  (Z X Y : (U.brew P).N)

abbrev laden (f : U.Shaft P X Y) : U.Shaft P (Z ⊗ₒ X) (Z ⊗ₒ Y) :=
  U.shaftLeft P X Y Z (U.shaftMove P X Y m f)


@[expose] def tug (w : Width) : U.Mine P w (pool U P w).cat where
  obj X := bottle U P w le_rfl (Z ⊗ₒ X)
  send X Y f := bottleMap U P w le_rfl _ _ (laden U P m Z X Y f)
  aid X := by
    unfold bottleMap
    refine Eq.trans ?_ ((pool U P w).map_aid _)
    refine congrArg _ (funext fun i ↦ ?_)
    unfold laden UFrame.shaftLeft UFrame.shaftMove
    erw [Stored.move_aid, Active.wl_aid, Wires.paneCoeff_aid]
    rfl
  seq X Y V f g := by
    unfold bottleMap
    erw [← ULPlan.map_seq]
    refine congrArg _ (funext fun i ↦ ?_)
    unfold laden UFrame.shaftLeft UFrame.shaftMove
    erw [Stored.move_seq, Active.wl_seq, Wires.paneCoeff_seq]
    rfl
  add X Y f g := by
    unfold bottleMap
    erw [← ULPlan.map_add]
    refine congrArg _ (funext fun i ↦ ?_)
    unfold laden UFrame.shaftLeft UFrame.shaftMove
    erw [Stored.move_add, Active.wl_add, Wires.paneCoeff_add]
    rfl
  respects X Y f g h :=
    bottle_eq U P w _ _ _ _ <| U.shaft_left_eq _ _ _ _ _ _ _ <| U.shaft_move_eq _ _ _ _ _ _ _ h
  inv X f h :=
    bottle_iso U P w _ _ _ <| U.shaft_left_iso _ _ _ _ _ _ <|
      U.shaft_move_iso _ _ _ _ _ _ <| U.shaft_iso _ _ _ _ _ h

end OAI.NumberTheory.Langlands.Reservoir
