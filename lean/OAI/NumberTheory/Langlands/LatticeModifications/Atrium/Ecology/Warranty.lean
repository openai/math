module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Prepared
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty

/-! # Warranty at each actual pod -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [VelocityKit.{0}]

theorem Atrium.Ecology.warranty {W : Palace S} [W.Prepared]
    {c : Census} (h : W.Ecology c) (p) (hp : S.Strong p) (e) (l : S.Scope p) :
    (W.act p e).Warranty W.shop l (W.fleet p) where
  ready := W.foundryReady
  official := W.official
  gears := rfl
  polished := ⟨(W.brightAll p e).full, (W.fit p e).back⟩
  rent := (W.fit p e).rent
  aligned := (W.fit p e).aligned
  member := W.member p e
  income := h.income (W.good_o p e hp l)

end OAI.NumberTheory.Langlands.LatticeModifications
