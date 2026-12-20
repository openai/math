/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Analytic
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Scale
open Growth

/-- Scale with room in the test horizon for exponentiating moderate sizes. -/
class Pocket (G : Scale) : Prop where
  gap' : 1 ≺ₐ[G.v] hlog horizonH

end OAI.NumberTheory.RankCircuits.NSA.Scale
