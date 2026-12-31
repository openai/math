module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ZephyrMark
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Unquoted cost before the record quotient
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Seat

open ArithmeticIntersections Arith Supply
open scoped Ac

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}]
  {W : Palace S}

variable (x : Seat W)

/-- Raw dye at the seat: subobject of ambient currency. -/
def stain (w : Sigils) (p : W.bg.Cuts S x.sys w) :
    Sb ((x.actor.eye ()).eval (x.actor.wire (W.foundry.coin w))) :=
  x.dress.special.sp (W.foundry.dye w p)

lemma stain_inf (w) (p q : W.bg.Cuts S x.sys w) :
    x.stain w (p ⊓ q) = x.stain w p ⊔ x.stain w q := by
  unfold stain Foundry.dye
  erw [WireSys.toOp_inf, TensorPP.cyl_sup]
  exact x.dress.direct.base.app_sup _ _

lemma stain_antitone (w) : Antitone (x.stain w) := by
  intro p q h
  have e := x.stain_inf w p q
  rw [inf_of_le_left h] at e
  exact le_sup_right.trans_eq e.symm

private lemma stained_rank {Y} (p : x.sys.op.pred Y) :
    rk (show Sb ((x.actor.eye ()).eval (x.actor.wire Y)) from x.dress.special.sp p)
      = rk p := by
  let q : Sb ((x.actor.eye ()).eval (x.actor.wire Y)) := x.dress.special.sp p
  have h := x.dress.port.rk_tag (X := Y) q
  have e : x.dress.port.W = 1 := x.dress.armor.w ()
  rw [e, div_one] at h
  exact h.symm.trans (x.dress.special.rk_sp _)

private lemma stained_top (Y) :
    rk (⊤ : Sb ((x.actor.eye ()).eval (x.actor.wire Y))) = x.sys.op.mass Y := by
  have h := stained_rank x (Y := Y) ⊤
  erw [x.dress.special.sp_top] at h
  exact h

lemma gap_stain (r : W.foundry.Ready) (a : x.actor.Staffed)
    (w) (p : W.bg.Cuts S x.sys w) :
    gap ⊤ (x.stain w p) = rk p * (W.bg.fuel S).ribbon w := by
  let Y := W.foundry.ribbon.v w
  let X := (W.bg.lib S).v w
  have e : x.sys.op.mass Y = (W.bg.fuel S).ribbon w :=
    (congrFun (Backdrop.Opals.annual_mass a) Y).trans (r.calibration _)
  rw [gap, top_inf_eq, stained_top]
  unfold stain
  erw [stained_rank]
  change x.sys.op.mass (X.op ⊗ₒ Y) - rk (x.sys.op.ten.cyl Y (x.sys.toOp X p)) = _
  erw [WireSys.mass_tensor, WireSys.mass_op, WireSys.rk_cyl, WireSys.rk_toOp,
    e, sub_mul, sub_sub_cancel]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Seat
