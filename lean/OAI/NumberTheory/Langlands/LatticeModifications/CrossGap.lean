module

public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesCross
public import OAI.NumberTheory.Langlands.MatricesDab
public import OAI.NumberTheory.Langlands.AG.Op.Gap
public import OAI.NumberTheory.Langlands.AG.ChowEuler

/-! # The cutoff defect law for exchanges -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  [ChowBM k] [Biv (Space k)] [Orientation k]
  (n : ℕ) (E : Type) [Finite E]
  [Crossing p k n E]

class CrossGap : Prop where
  gap (x y : Step n E) (hx : x.rank = 1) (hy : y.rank = 1) :
    (Corr.bare p k x y).UGap (eulerOn (pair.blot p k x y y.down)
      (pair.blot p k x y y.down).zeroSet)

end OAI.NumberTheory.Langlands.LatticeModifications
