module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duct
import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.Cast
import OAI.NumberTheory.Langlands.LatticeModifications.Crown.Unfurl
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LiningMake
import OAI.NumberTheory.Langlands.AG.Concrete.ModelClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.NearClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance]
  Wall.lining Wall.landAPI AG.ampleAPI AG.vNearAPI

open scoped Concrete AG.Concrete

public theorem ductAPI {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} (l : S.Scope p) : DuctAPI l := by
  constructor
  intro I _ _ g D D' k k'
  exact Crown.unfurls_of_pour WildSpring.Branch.pour k k'

end OAI.NumberTheory.Langlands.LatticeModifications
