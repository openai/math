module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.SumTransfer

/-!
# Abstract array hull
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch

variable {ι : Type} {J : Reg ι} {X Y : Type*}

/-- A relation between column values (one per choice of index sequence)
and the value of the array. Uniform closure, used to define arrays on
completed spaces. -/
def Hull [MetricSpace X] [MetricSpace Y]
    (R : (Index J → X) → Y → Prop)
    (x : Index J → X) (y : Y) : Prop :=
  ∀ ε > (0 : ℝ), ∃ f g, R f g ∧ (∀ j, dist (x j) (f j) ≤ ε) ∧ dist y g ≤ ε

/-- In sampling columns of a continuous family, use the compact UL limit. -/
def pick (U : Ultrafilter ι) (J : Reg ι)
    {K : Type*} [TopologicalSpace K]
    (z : ∀ i, J i → K) (f : K → X)
    (j : Index J) : X :=
  f ((U.map fun i => z i (j i)).lim)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
