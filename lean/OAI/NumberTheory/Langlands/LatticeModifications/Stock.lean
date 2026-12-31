module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumCore
public import OAI.NumberTheory.Langlands.Low.Dock.KnobLabel
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.StorageFinite

/-! # More resources per physical pod -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

structure Place.Podium.Stored {B : Backdrop} (a : Place.Podium B) : Prop where
  dock : ∃ D : Low.Dock a.A a.R.F, D.Fits a.R.door
  attained : (a.cast.seq (genT _)).wireSys.Attained
  pulls : a.A.S.Pulls

namespace Atrium
variable (W : Atrium S)

class Stocked : Prop where
  stored (p e) : (W.venue p e).Stored

theorem stored [W.Stocked] (p e) : (W.venue p e).Stored :=
  Stocked.stored (W := W) p e

end Atrium
end OAI.NumberTheory.Langlands.LatticeModifications
