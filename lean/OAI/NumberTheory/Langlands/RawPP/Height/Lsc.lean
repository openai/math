module

public import OAI.NumberTheory.Langlands.RawPP.Height
public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import Mathlib.Topology.Semicontinuity.Defs

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Height

variable {C : Ac} {S : RankPP C ℝ}

/-- Lower semicontinuity of height in the rank metric. -/
def Lsc (h : S.Height) : Prop :=
  ∀ X : C, LowerSemicontinuous fun p : S.pred X => h p

end OAI.NumberTheory.Langlands.RawPP.Height
