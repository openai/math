/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Plus
public import OAI.NumberTheory.RankCircuits.WFlags.PassagePlus

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ
open Square

theorem passagePlus : PassagePlus where
  le := Setup.Sail.plus_le
  ge := Setup.Sail.plus_ge

end OAI.NumberTheory.RankCircuits.SQ
