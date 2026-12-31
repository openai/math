module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Feast

import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Serve
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.LiftClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.PrincipalizeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SeasonClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall

variable {R : Roster}

theorem banquetLaw (S : Shape R) : BanquetLaw S := by
  have := Wall.seasonAPI S
  open scoped AG.Concrete Concrete in
    exact Victuals.Meal.banquetLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Link
