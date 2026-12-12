module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Activation
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SignReversal
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Tariff
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDiskWalk

/-! # The theta comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter
open scoped UpperHalfPlane MatrixGroups Topology

variable [Digit]

/-- Example heat time. -/
def CuspComparison.shallow (k : ℝ) : ℝ := k * Real.log k ^ (3 / 5 : ℝ)

/-- Moving times before the thermal deadline k log k. -/
structure CuspComparison.Early {α : Type} (l : Filter α) (k d : α → ℝ) : Prop where
  pos (i) : 0 < d i
  early : Tendsto (fun i => d i / (k i * Real.log (k i))) l (𝓝 0)

namespace StateSpace
variable {A : Arena} {t : Therm} {ι : Type} [Finite ι]

/-- Homogeneity for the repeated action on label pairs. -/
def Balanced (f : ℍ → ComplexState A t ι) : Prop :=
  ∀ (g : SL(2,ℝ)) τ, f (g • τ) = (f τ).act (scene ι g)

/-- Spelling of the heat flow in the hyperbolic plane. -/
def simmer (f : ℍ → StateSpace A t ι) (d : ℝ) : ℍ → StateSpace A t ι :=
  SurfaceEnergy.Heat.flow (k := .hyp) f d

end StateSpace

variable {α S : Type} [MeasurableSpace S]

namespace CuspComparison

/-- The conclusion of theta comparison. -/
structure Gentle (l : Filter α) {A : α → Arena} {ι : Type} [Finite ι]
    (p : ℍ → S) (f : ∀ i, ℍ → ComplexState (A i) .unit ι) (k d : α → ℝ) : Prop where
  const (i) (z w : ℍ) :
    dist (StateSpace.simmer (f i) (d i) z) (f i z) = dist (StateSpace.simmer (f i) (d i) w) (f i w)
  motion (z : ℍ) :
    Tendsto (fun i => dist (StateSpace.simmer (f i) (d i) z) (f i z) ^ 2 /
      Real.log (k i)) l (𝓝 0)
  cost :
    Tendsto (fun i => d i * StateSpace.price p (StateSpace.simmer (f i) (d i)) /
      Real.log (k i)) l (𝓝 0)

/-- Theta comparison (comparison property for the chosen activation). -/
def Comparison (l : Filter α) {A : α → Arena}
    (p : ℍ → S) (a : ∀ i, ComplexState (A i) .unit Unit) (k : α → ℝ) : Prop :=
  ∀ (ι : Type) [Finite ι] [Nonempty ι]
    (f : ∀ i, ℍ → ComplexState (A i) .unit ι),
    (∀ i, StateSpace.Balanced (f i)) → (∀ i, LocallyLipschitz (f i)) →
    Tendsto (fun i => dist (f i UpperHalfPlane.I)
      (StateSpace.cfamily fun _ => a i) ^ 2 / Real.log (k i)) l (𝓝 0) →
    ∀ d : α → ℝ, Early l k d → Gentle l p f k d

end CuspComparison

/-- Theta comparison, as needed also in the grid construction. -/
abbrev Activation.Theta {B : Batch α} (a : Activation B)
    (K : LogScale B.U) (p : ℍ → S) : Prop :=
  CuspComparison.Comparison B.U p (a.plus .unit) K.height

end OAI.NumberTheory.Transcendence.PeriodBounds
