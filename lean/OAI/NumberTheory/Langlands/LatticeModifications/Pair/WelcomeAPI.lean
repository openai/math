module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.Welcomes
public import OAI.NumberTheory.Langlands.Format
public import OAI.NumberTheory.Langlands.Price.HalfComplete

/-!
# API for positive subobject generation

Rank-completeness on the observation side ensures order joins are
approximated in length.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

class WelcomeAPI : Prop where
  welcomes {s : Format} {C : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E] [LengthComplete E]
    {R : Screen s C E} {P : Price C} (h : R.Projects P) (d : P.DirectComplete) :
    R.grid.Welcomes

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
