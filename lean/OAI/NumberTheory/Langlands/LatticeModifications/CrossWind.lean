module

public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesPair
public import OAI.NumberTheory.Langlands.AG.Op.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.WordDim

/-!
# Cover of two-step incidence
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [BM (Space k)] [Biv (Space k)]

class CrossWind : Prop where
  wind {x y : Step n E} (hx : x.rank = 1) (hy : y.rank = 1) :
    Op.Wind (pair.fst p k [x,y] [y,x] ≫ chain.src ..) (wordDim [x,y])

end OAI.NumberTheory.Langlands.LatticeModifications
