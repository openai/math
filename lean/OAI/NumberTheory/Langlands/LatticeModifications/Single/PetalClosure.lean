module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Petal
import OAI.NumberTheory.Langlands.LatticeModifications.Single.PetalProof
import OAI.NumberTheory.Langlands.LatticeModifications.Single.NarrowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.CoastClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.AuctioneerClosure

/-!
# Activation of PetalAPI
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

public theorem petalAPI : PetalAPI := by
  constructor
  intro I _ _ _ _ _ _ _ h
  let := narrowAPI
  let := Cuisine.Tide.coast
  let := Pair.Illum.auctioneer
  let := Pair.Illum.CoreLaw.proved
  exact petalProof h

end OAI.NumberTheory.Langlands.LatticeModifications.Single
