module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Pricing
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.PricingProof
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.CourtAPI.CourtClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.ClimbClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

theorem pricingAPI {R : Roster} (S : Shape R) : PricingAPI S := by
  let := AG.ampleAPI
  let := AG.Grass.api
  let := Rialto.CourtAPI.proved
  let := AG.chartedAPI R.k
  let := landAPI S
  let := Crewed.climbLaw S
  exact pricing

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
