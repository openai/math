module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScreen

/-! # Inspecting geometric points -/
@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
variable {R : Roster}

def Watch (S : Shape R) : Prop :=
  ∀ (K : Type) [Field K] [Algebra R.k K] [IsAlgClosed K]
    (x : S.atlas ⊤ (CommAlgCat.of R.k K)),
    ∃ i : Inspector S (CommAlgCat.of R.k K), i.x = x

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
