module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ClockWorks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model.Coin

/-!
# Root criterion for mask supply

Used with the strict stage. The base lab is faithful on the background
and contains the clear operators; the stage word is complete in base rank
on sets of bounded height.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open Forms

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W}
  {M : Type} {d : M → Model k P}

open Filter Topology

/-- Root conditions. -/
structure MaskRoot (B : Stage d) (b : M) (s : Scores A (d b).R) : Prop where
  faithful {I f g} : f ∈ B.bg I → g ∈ B.bg I → f b = g b → f = g
  rat (a) : s.rat (B.read b a)
  clear (i) (x) : x ∈ (d b).onWord {i} → s.Clear x →
    ∃ f ∈ B.bg {i}, f b = x
  complete (I) (C : ℝ) (a : ℕ → B.Chart) :
    (∀ n, a n ∈ B.word I) →
    (∀ n, s.height (B.read b (a n)) ≤ C) →
    (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      s.rank (B.read b (a m) - B.read b (a n)) ≤ ε) →
    ∃ z ∈ B.word I,
      Tendsto (fun n => s.rank (B.read b (a n) - B.read b z)) atTop (𝓝 0)

/-- Criterion. -/
def MaskRootAPI : Prop :=
  ∀ {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W}
    {M : Type} {d : M → Model k P} {B : Stage d} {b : M}
    {s : Scores A (d b).R} [s.Play (d b)],
  B.MaskRoot b s → (d b).CompleteWord s → (d b).SliceBound s →
  (d b).HasCoin s → (d b).Reshuffle s →
  B.HasMasks (fun a => s.height (B.read b a))

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
