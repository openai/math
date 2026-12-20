module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Local.Flight
public import OAI.NumberTheory.RankCircuits.LT.CFT.Seam
public import OAI.NumberTheory.RankCircuits.LT.Base.Good

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

theorem donePost : Post where
  index := Local.index
  unit t _ _ _ h good := Local.units_norm t h (fun y => by
    simpa only [Spot.norm_p] using good.norm_zpow _ y.ne_zero)
