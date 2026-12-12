module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Normalized pair (*Arithmetic estimates* §E.6)
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

class PairingFacts : Prop where
  turn (ι : Type) [Fintype ι] [DecidableEq ι] :
    let g := (Real.sqrt 2)⁻¹ • Matrix.fromBlocks (1 : Matrix ι ι ℝ) (-1) 1 (1 : Matrix ι ι ℝ)
    star g * g = 1
  unnormalized [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell) :
    x.lowOut x = x.dial (Real.log √2) ∧ x.highOut x = x.dial (-Real.log √2)

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
