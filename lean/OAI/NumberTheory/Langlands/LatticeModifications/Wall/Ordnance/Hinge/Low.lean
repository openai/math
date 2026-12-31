module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Follows
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLedger
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RigBunker
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume

/-! Ordinary hinge. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG

variable {R : Roster} {S : Shape R}

structure Hinge (A : Ordnance S) (L : A.D.Trace → A.bunker.Ledger) : Prop where
  paid {ν} : A.D.Balanced ν → (L ν).Paid
  gross {ν} : A.D.Balanced ν → ∀ (X : A.Rig) w,
    ((L ν).crop X).gross (X.farm.hrz w) = ν 1 * S.volume w
  follows (X : A.Rig) : Farm.Follows A.D fun ν => (L ν).crop X

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
