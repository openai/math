module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Stack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryIdeal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

variable {W k : Type} [Field k] {P : Pool W}
variable {G : Ground} {A : Arena G}
variable {M : Type} {m : M → Model k P} (B : Stage m) (i : M) (s : Scores A (m i).R)

/-- The unary orders on a stack, from the depth assay of chart elements read at pose i.
Total definition: if the chart ideal fails to define an equation, returns ⊤. -/
def umarks : Marks G.Pt B.stack where
  ord b := B.stackEq (B.unaryIdeal i s b)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
