module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.Motif
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.Fiber
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.KiteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

/-! Activation for `Fiber`. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vitrine

open scoped AG.Concrete
open scoped Concrete

theorem fiber (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (hp : ∀ x : k, ∃ i : ℕ, 0 < i ∧ x ^ (p ^ i) = x) : Fiber p k hp := by
  have := AG.chowField k p
  intro A o b l hl
  exact fiber_of p k hp b hl

end OAI.NumberTheory.Langlands.LatticeModifications.Vitrine
