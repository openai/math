module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossGap
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossWind
public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio.Ratios
public import OAI.NumberTheory.Langlands.LatticeModifications.TwoTerms
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Resolution
import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio.RatioProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.StripeClosure
import OAI.NumberTheory.Langlands.AG.Concrete.DescentClosure

/-! # Exchange closure -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG
open scoped AG.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E]

@[scoped instance] theorem ledger : Fix.Ratio.Ledger p k n E := by
  have := chowField k p
  exact Fix.Ratio.ledger ..

@[scoped instance] theorem crossingLaws : CrossingLaws p k n E := by
  have := chowField k p
  exact crossing_success p k n E (CrossProof.exists_crossing ..)

@[scoped instance] theorem crossGap : CrossGap p k n E := by
  have := chowField k p
  exact CrossProof.crossGap ..

@[scoped instance] theorem crossWind : CrossWind p k n E := by
  have := chowField k p
  exact CrossProof.wind ..

theorem recipe : ExchangeRecipe p k n E := by
  have := chowField k p
  exact CrossProof.recipe ..

theorem twoTerms : TwoTerms p k n E := by
  have := chowField k p
  exact CrossProof.twoTerms ..

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
