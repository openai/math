module

public import OAI.NumberTheory.Langlands.MatricesCast
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.MillProof
import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Payout

/-!
# The bound from Grassmannian cells: activation
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG
open scoped AG.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
  (n : ℕ) (E : Type) [Finite E]

@[scoped instance]
theorem cellCount : Fix.CellCount p k n E := by
  have := chowField k p
  exact CastProof.payout (CastProof.mill k p)

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
