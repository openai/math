module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.RecordChange
import OAI.NumberTheory.Langlands.LatticeModifications.Single.Stall.RecordChangeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.PanLaw.PanClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.AuctioneerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.CoastClosure

/-!
# Record change API
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open Filter Pair Pair.Illum

attribute [local instance] CoreLaw.proved PanLaw.proved
  ValueAPI.proved PlotAPI.proved auctioneer Cuisine.Tide.coast

theorem recordChangeAPI : RecordChangeAPI := by
  exact { step h i j k l m n := Stall.change_step h i j k l m n }

end OAI.NumberTheory.Langlands.LatticeModifications.Single
