module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare.Jets
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete

/-!
# Jet credentials (absolute)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare

variable {R : Roster} {S : Shape R}

open AG Space
open scoped Concrete

def Sparks (f : S.Flare) : Prop :=
  ∀ [Good (pt R.k)], f.Jets

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare
