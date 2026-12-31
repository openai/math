module

public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesOrientation
public import OAI.NumberTheory.Langlands.AG.Integrate

/-! # Top detection on single-rank towers -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
  [PerfectRing k p] (n : ℕ) (E : Type)
  [BM (Space k)] [Biv (Space k)] [ChainOrientation p k n E]

class SingleTop : Prop where
  detect {w : List (Step n E)} (d : ∀ s ∈ w, s.rank = 1)
    {X : Space k} {i : X ⟶ chain p k w} {x}
    (s : IsPullback i X.toPt (chain.src ..) x)
    {α : A X} (ha : α.HasDegree (wordDim w))
    (e : ((chain.orient p k w).base s).integral α = 0) :
    α = 0

end OAI.NumberTheory.Langlands.LatticeModifications
