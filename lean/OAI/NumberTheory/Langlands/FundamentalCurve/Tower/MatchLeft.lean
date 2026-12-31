module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Picture
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Site

/-!
# The standard span uses the original unary stack and action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard _root_.CategoryTheory Shape

variable {B : Base} [B.R.NeutralTensor]
variable (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

local notation "u" => Context.free T.high.ground.Z 1

def leftShift (z : T.high.ground.Z) : T.canvas.Arrow left left :=
  arrow _ trivial z.1 z.2

theorem span_on_left :
    let C := T.canvas
    let D := T.high.game.diagram
    let i := index C.K left
    C.sheet.obj i = D.obj u ∧
    (∀ z, C.sheet.map (T.leftShift z) = D.map (Context.shift u z)) ∧
    (∀ X : (C.sheet.obj i).Test, C.sheet.unit X = D.unit X) ∧
    ∀ z w X,
      C.sheet.mult (T.leftShift z) (T.leftShift w)
        (h := T.leftShift (w*z)) rfl X =
      D.mult (Context.shift u z) (Context.shift u w) (Context.shift_mul ..).symm X :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
