module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
public import OAI.NumberTheory.Langlands.AG.Cup.Shift

/-!
# Raw degree change-of-level
The weight promos of raw roots are compatible with cap by the level
orientation.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChartChow R.k] [Good (pt R.k)]

class ChangeLaw : Prop where
  shift {m l : ℕ} [NeZero m] [NeZero l] (h : (m : ℕ∞) ≤ l) :
    Cup.Shift (S.rawDegree m) (S.rawDegree l) (.op (S.forgetOp h)) 1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
