module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.GD.Airy

/-! # A geometric property for using total-space WK -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
open AG Space

variable {R : Roster} {S : Shape R} {O : Layer S}

structure Coast (M : Farm O) : Prop where
  chart : Charted M.space
  airy : M.gd.Airy
  flat : Flat M.gd.src
  cart : M.gdSp.Cart
  closed : ClosedImm M.spIncl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
