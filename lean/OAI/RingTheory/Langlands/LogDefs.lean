module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Logarithmic series
-/

@[expose] public noncomputable section

namespace OAI.RingTheory.Langlands

variable {A : Type*} [Ring A]

/-- Term of index `n` (degree `n+1`) in the logarithm at `x`. -/
def pLogTerm (x : A) (n : ℕ) : A :=
  -(Ring.inverse ((n + 1 : ℕ) : A) * (1 - x) ^ (n + 1))

variable [TopologicalSpace A]

/-- The logarithmic series at `x` (near `1`). -/
def pLog (x : A) : A :=
  ∑' n, pLogTerm x n

end OAI.RingTheory.Langlands
