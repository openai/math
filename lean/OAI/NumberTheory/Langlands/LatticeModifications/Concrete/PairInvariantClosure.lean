module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPair
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.PairInvariant
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure

/-! # Rational invariance closure -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG
open scoped AG.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E]

@[scoped instance] theorem rationalInvariance : MarkActionLaws p k n E := by
  exact markActionLaws ..

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
