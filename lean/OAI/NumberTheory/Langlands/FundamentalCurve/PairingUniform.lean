module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GameBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowScores

/-! # Uniform growth in context -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- Same relative poses inside each cluster. -/
def Context.Relative {Z : Type} [Div Z] (c : Context Z) (x y : c.Pose) : Prop :=
  ∀ i j, c.part.r i j → x i / x j = y i / y j

open TimeGroup

variable {G : Ground} {A : Arena G} {M ι : Type}

/-- Growth bound uniform in an index, with costs. -/
def Scores.Uniform (s : Scores A M) (c : Context G.Z) (f : ι → c.Pose → M)
    (cost : ι → ℝ) : Prop :=
  ∀ y, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, c.Relative x y → ∀ i,
    s.height (f i x) ≤ C * cost i * ∑ j, scale (x j)

/-- Uniform growth bound for a family in the chart. -/
abbrev Game.Uniform {k : Type} [Field k] (g : Game G k) (s : Scores A g.R)
    (c : Context G.Z) (f : ι → g.Chart c) (cost : ι → ℝ) : Prop :=
  s.Uniform c (fun i x => g.read x (f i)) cost

end OAI.NumberTheory.Langlands.FundamentalCurve
