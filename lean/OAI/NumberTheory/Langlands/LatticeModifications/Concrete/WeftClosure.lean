module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.LoomEuler
public import OAI.NumberTheory.Langlands.LatticeModifications.Weft
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileClosure
import OAI.NumberTheory.Langlands.LatticeModifications.InsertionProof
import OAI.NumberTheory.Langlands.LatticeModifications.WeftPair
import OAI.NumberTheory.Langlands.LatticeModifications.LoomProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesClosure
import OAI.NumberTheory.Langlands.AG.Concrete.StripeClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Grass.Closure

/-!
# Closure: tile insertion and self-pairing
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open AG
open scoped AG.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k]
  (n : ℕ) (E : Type) [Finite E]

section
variable [CharP k p]

@[scoped instance 100]
theorem tileInsertion : InsertionLaws p k n E := by
  have := chowField k p
  exact insertionLaws ..

@[scoped instance 100]
theorem weftSelf : WeftSelfPair p k n E := by
  have := chowField k p
  exact weftSelfPair

end

@[scoped instance 100]
theorem loomEuler [ChowField k] : LoomEulerLaw k n E := by
  have : Fact (ringChar k).Prime := ChowField.prime
  exact LoomEulerLaw.of_formula (ringChar k)

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
