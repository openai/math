module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! Scoped instances for the algebraic structures of normed spaces. -/

namespace OAI

/-!
# Optional instance shortcuts for normed hierarchies

Nested CLM expressions can be painfully slow to elaborate.  Even addition
of two 4x-nested CLMs can fail instance synthesis due to instance argument
diamonds. This module supplies an optional `open scoped Yamabe.NormedInstances`
which gives priority to deriving e.g. topology and addition by projection
from a `NormedAddCommGroup` whenever possible, and module structure from
a real normed space whenever possible. It memoizes these projection paths
with reducible instances, and provides direct shortcuts for real
`ContinuousLinearMap` and `ContinuousAlternatingMap` spaces based on
Mathlib's instances. There is no new mathematical content.

This can drastically accelerate instance synthesis and definitional equality
on nested CLM expressions, but your mileage may vary. As always with instance
priority tweaks:

* unrelated syntheses can slow down or run into diamonds.
* be alert to data instance changes (e.g., in contexts with multiple norms
  simultaneously).
* cross-file diamonds: discourage opening this scope on foundational APIs
  with many clients unless necessary, especially those already using custom
  instance priorities. Local `open scoped Yamabe.NormedInstances in` is an option.

Nothing takes effect without opening the scope.
-/

@[expose] public section
noncomputable section

namespace Yamabe.NormedInstances

section
variable {E : Type*} [n : NormedAddCommGroup E]
include n
@[reducible] scoped instance (priority := 5000) : SeminormedAddCommGroup E := inferInstance
@[reducible] scoped instance (priority := 5000) : AddCommGroup E := inferInstance
@[reducible] scoped instance (priority := 5000) : AddGroup E := inferInstance
@[reducible] scoped instance (priority := 5000) : SubNegMonoid E := inferInstance
@[reducible] scoped instance (priority := 5000) : Neg E := inferInstance
@[reducible] scoped instance (priority := 5000) : Sub E := inferInstance
@[reducible] scoped instance (priority := 5000) : AddCommMonoid E := inferInstance
@[reducible] scoped instance (priority := 5000) : AddMonoid E := inferInstance
@[reducible] scoped instance (priority := 5000) : AddZeroClass E := inferInstance
@[reducible] scoped instance (priority := 5000) : Add E := inferInstance
@[reducible] scoped instance (priority := 5000) : Zero E := inferInstance
@[reducible] scoped instance (priority := 5000) : PseudoMetricSpace E := inferInstance
@[reducible] scoped instance (priority := 5000) : UniformSpace E := inferInstance
@[reducible] scoped instance (priority := 5000) : TopologicalSpace E := inferInstance
@[reducible] scoped instance (priority := 5000) : Norm E := inferInstance
@[reducible] scoped instance (priority := 5000) : Dist E := inferInstance
variable [v : NormedSpace ℝ E]
include v
@[reducible] scoped instance (priority := 5000) : Module ℝ E := inferInstance
@[reducible] scoped instance (priority := 5000) : DistribMulAction ℝ E := inferInstance
@[reducible] scoped instance (priority := 5000) : MulAction ℝ E := inferInstance
@[reducible] scoped instance (priority := 5000) : SemigroupAction ℝ E := inferInstance
@[reducible] scoped instance (priority := 5000) : SMul ℝ E := inferInstance
end

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
scoped instance (priority := 6000) : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
scoped instance (priority := 6000) : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

scoped instance (priority := 6000) [CompleteSpace F] :
    CompleteSpace (E →L[ℝ] F) := inferInstance
scoped instance (priority := 6000) [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    FiniteDimensional ℝ (E →L[ℝ] F) := inferInstance

variable {ι : Type*} [Fintype ι]
scoped instance (priority := 6000) :
    NormedAddCommGroup (E [⋀^ι]→L[ℝ] F) := inferInstance
scoped instance (priority := 6000) :
    NormedSpace ℝ (E [⋀^ι]→L[ℝ] F) := inferInstance
scoped instance (priority := 6000) [CompleteSpace F] :
    CompleteSpace (E [⋀^ι]→L[ℝ] F) := inferInstance
end

end Yamabe.NormedInstances

end

end

end OAI
