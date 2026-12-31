module

public import OAI.NumberTheory.Langlands.LatticeModifications.Medallion.ABI

import OAI.NumberTheory.Langlands.LatticeModifications.Medallion.Sale
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MeteredClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.AuctioneerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.SalesmanClosure

/-!
# Medallion activation
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Medallion

public theorem haveAPI : API := by
  exact @api_of Pair.Illum.CoreLaw.proved Pair.Illum.metered Pair.Illum.auctioneer
    Pair.Illum.salesman

end OAI.NumberTheory.Langlands.LatticeModifications.Medallion
