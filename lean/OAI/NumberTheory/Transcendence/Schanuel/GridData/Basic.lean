module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Transmission
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Filtration

/-!
# Grid interpolation

Given a transmission at each scale and the specified growth condition on `N`,
the grid theorem produces an active filtration for every `0 < β < 1`.
The lower bound `(1 - β) / 3` is independent of the scales.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Filter Topology

structure GridData (A : StateSpace) (k : ℝ) where
  index : Type
  thermalScale : Presentation.ThermalScale index
  temp : thermalScale.temp = thermalScale.eps
  E : ThermalSystem thermalScale
  kit : E.Kit
  P : Pattern thermalScale
  k_eq : P.k = k
  B : Broadcast
  T : Transmission E P B A

/-- An active filtration exists for each admissible parameter. -/
def GridData.FiltrationExists : Prop :=
  ∀ [StateSpace.Facts] {ι : Type} (M : DigitScale ι),
    Tendsto (fun i => (M.N i : ℝ) / (M.k i * √(M.r i))) M.U (𝓝 0) →
    (∀ i, Nonempty (GridData (M.arena i) (M.k i))) →
    ∀ β : ℝ, 0 < β → β < 1 →
    Nonempty (MovingFlags.ActiveFiltration M β ((1 - β) / 3))

end OAI.NumberTheory.Transcendence.Schanuel
