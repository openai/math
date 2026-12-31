module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.Cyclone

/-! # The traffic breeze -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

def trade (c : S.Center) : c.Breeze :=
  (uAtlas.breeze R.p R.k R.σ (S.room 1 c.i) c.a).pull (S.slotMap 1 c.i)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
