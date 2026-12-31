module

public import OAI.NumberTheory.Langlands.HilbRep.Vector
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Seminorms on smooth vectors (definition)

See `SemiBasic` for properties. These norms define the Fréchet topology
(ordinarily none of the norms individually does).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] (π : HilbRep G)

/-- Maximum Hilbert norm of derived action by lists of length ≤ n
in the unit ball of the Lie algebra. -/
def semi : ℕ → Seminorm ℂ π.Smooth
  | 0 => (normSeminorm ℂ π).comp π.sVal.toLinearMap
  | n+1 => semi n ⊔ ⨆ X : Metric.closedBall (0 : LieAlg G) 1,
      (semi n).comp (π.dρ X).toLinearMap

end OAI.NumberTheory.Langlands.HilbRep
