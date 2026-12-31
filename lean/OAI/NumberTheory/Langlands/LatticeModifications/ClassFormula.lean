module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.SplitResidue
public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.LocFormula
public import OAI.NumberTheory.Langlands.AG.Orientation

/-! # Fixed-point formulas with Chern classes -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E]
  [ChowBM k] [Biv (Space k)] [Orientation k]
  [ChainOrientation p k n E] [CorrMatrix p k n E]

namespace Fix

structure ClassFormula {K : Type 1} [Field K] (φ : A (torus p k n E) →+* K)
    (ι : Frac n E ℚ →+* K) : Prop extends LocFormula φ ι where
  chern (e : E) (i : Fin n) : φ (chern (weightLine p k e i) 1) = ι (z ℚ e i)

end Fix

variable (p k n E)

class MatrixFormula : Prop where
  exists_formula : ∃ (K : Type 1) (_ : Field K)
    (φ : A (Fix.torus p k n E) →+* K) (ι : Fix.Frac n E ℚ →+* K), Fix.ClassFormula φ ι

end OAI.NumberTheory.Langlands.LatticeModifications
