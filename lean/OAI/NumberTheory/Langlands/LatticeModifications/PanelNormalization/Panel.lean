module

public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.Panel
public import OAI.NumberTheory.Langlands.AG.Orientation

/-! # Normalization of chain orientation -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) (E : Type) [Finite E]
    [ChowBM k] [Biv (Space k)] [Orientation k]
    [ChainOrientation p k n E]

class PanelNormalization : Prop where
  panel (s : Step n E) :
    (ChainOrientation.step s).post (chain.panel p k s) (chain.panel_π ..) =
      flatOp _

end OAI.NumberTheory.Langlands.LatticeModifications
