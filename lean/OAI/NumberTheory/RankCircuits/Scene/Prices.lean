module

public import OAI.NumberTheory.RankCircuits.Scene
public import OAI.NumberTheory.RankCircuits.MNP

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Scene

/-- Every finite site set admits modular distances realizing
all nominal within-apartment distances. -/
def ModularPrices (S : Scene) : Prop :=
  ∀ s : Finset S.Site, ∃ d, Modular.Distances s d ∧
    ∀ (x y : s) (r : ℝ), Step x.val y.val r → d x y = r

end OAI.NumberTheory.RankCircuits.Scene
