module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Kit
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Balance
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Recipe.Beam
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Recipe.Valid.Blend
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Recipe.Rider.Cube
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Bill.Valid.Late
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Bill.Valid.Square

/-!
# Ingredient proofs
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open Pillar

theorem kit [Balance] [WageKit] : Kit where
  backed t v g := {
    rates := g.rates v
    quote := g.quote v
    exact := g.quote_zero v
    free := g.free v
    pays := g.pays v t Balance.trans
    walks team rider := rider.walks g v t team
  }
  beam _ v g _ _ _ _ b := b.pays g v
  bill t v g b := {
    separates := b.separates g v
    late := b.late g v t
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
