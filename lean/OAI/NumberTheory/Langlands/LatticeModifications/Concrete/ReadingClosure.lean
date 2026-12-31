module

public import OAI.NumberTheory.Langlands.LatticeModifications.Corr.Splice
public import OAI.NumberTheory.Langlands.LatticeModifications.Panorama
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanoramaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.SpliceProof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.GoodBoundsClosure

/-! # Closure: chain and pair evaluation at approximations; splicing -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG
open scoped AG.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E]

@[scoped instance] theorem framed : Framing p k n E := by
  have := chowField k p
  have := AG.Concrete.ratBound p k
  exact framing p k n E

theorem evaluation : ViewTheorem p k n E := by
  exact Panorama.theorem ..

theorem splicing : Corr.SpliceRule p k n E := by
  have := chowField k p
  exact Corr.spliceRule

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
