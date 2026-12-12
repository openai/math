module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests
public import Mathlib.Analysis.Matrix.Normed

/-!
# Maxwell speed (*Arithmetic estimates* §E.6) — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

open scoped Matrix.Norms.Frobenius

class MaxwellDialLaw : Prop where
  RMaxwell_D_dial [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell) (h : x.Localized)
      (s v : ℝ) :
    ((x.dial s).D (x.dial v)).toReal =
      Nat.card ι * t.width * Real.log (√(Real.exp (2*s) + Real.exp (2*v)) / Real.exp s)
  RMaxwell_D_self [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell) (h : x.Localized) :
    (x.D x).toReal = Nat.card ι * t.width * Real.log 2 / 2
  RMaxwell_dist_dial [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell) (h : x.Localized)
      (s : ℝ) :
    dist x (x.dial s) ≤ 16 * t.width * √(Nat.card ι) * min |s| √|s|
  RMaxwell_normalizedLow_self [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell) :
    x.normalizedLow x = x
  RMaxwell_normalizedHigh_self [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell) :
    x.normalizedHigh x = x
  RMaxwell_lowOut_dial [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell) (s v : ℝ) :
    (x.dial s).lowOut (x.dial v) = x.dial (Real.log √(Real.exp (2*s) + Real.exp (2*v)))

class RMaxwellSpeedLaw : Prop where
  RMaxwell_lipschitz [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell) (h : x.Localized)
      {κ : Type} [Fintype κ] [DecidableEq κ] :
    LocallyLipschitzOn {g : Matrix κ κ ℝ | g.det ≠ 0}
      (fun g => (x.power κ).act (mixMatrix ι g))
  RMaxwell_shear_act_upper [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : StateSpace A t ι}
      (hx : x.RMaxwell) (h : x.Localized) (z : ℝ) :
    dist ((x.tensor x).act (Matrix.fromBlocks 1 (z • 1) 0 1)) (x.tensor x) ^ 2 ≤
      Nat.card ι * t.width ^ 2 * Real.log (1 + ‖z‖ ^ 2)
  RMaxwell_shear_act_lower [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : StateSpace A t ι}
      (hx : x.RMaxwell) (h : x.Localized) (z : ℝ) :
    dist ((x.tensor x).act (Matrix.fromBlocks 1 0 (z • 1) 1)) (x.tensor x) ^ 2 ≤
      Nat.card ι * t.width ^ 2 * Real.log (1 + ‖z‖ ^ 2)

class MaxwellSpeedLaw : Prop where
  Maxwell_lipschitz [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι} (hx : x.Maxwell) (h : x.Localized)
      {κ : Type} [Fintype κ] [DecidableEq κ] :
    LocallyLipschitzOn {g : Matrix κ κ ℂ | g.det ≠ 0}
      (fun g => (x.cpower κ).label (mixMatrix ι g))
  Maxwell_shear_label_upper [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι}
      (hx : x.Maxwell) (h : x.Localized) (z : ℂ) :
    dist ((x.ctensor x).label (Matrix.fromBlocks 1 (z • 1) 0 1)) (x.ctensor x) ^ 2 ≤
      Nat.card (ι × Bool) * t.width ^ 2 * Real.log (1 + ‖z‖ ^ 2)
  Maxwell_shear_label_lower [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι}
      (hx : x.Maxwell) (h : x.Localized) (z : ℂ) :
    dist ((x.ctensor x).label (Matrix.fromBlocks 1 0 (z • 1) 1)) (x.ctensor x) ^ 2 ≤
      Nat.card (ι × Bool) * t.width ^ 2 * Real.log (1 + ‖z‖ ^ 2)
  Maxwell_shear_wire_upper [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι}
      (hx : x.Maxwell) (h : x.Localized) (z : ℂ) :
    dist ((x.ctensor x).wire (Matrix.fromBlocks 1 (z • 1) 0 1)) (x.ctensor x) ^ 2 ≤
      Nat.card (ι × Bool) * t.width ^ 2 * Real.log (1 + ‖z‖ ^ 2)
  Maxwell_shear_wire_lower [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι}
      (hx : x.Maxwell) (h : x.Localized) (z : ℂ) :
    dist ((x.ctensor x).wire (Matrix.fromBlocks 1 0 (z • 1) 1)) (x.ctensor x) ^ 2 ≤
      Nat.card (ι × Bool) * t.width ^ 2 * Real.log (1 + ‖z‖ ^ 2)

export MaxwellDialLaw (RMaxwell_D_dial RMaxwell_D_self RMaxwell_dist_dial
  RMaxwell_normalizedLow_self RMaxwell_normalizedHigh_self RMaxwell_lowOut_dial)
export RMaxwellSpeedLaw (RMaxwell_lipschitz RMaxwell_shear_act_upper RMaxwell_shear_act_lower)
export MaxwellSpeedLaw (Maxwell_lipschitz Maxwell_shear_label_upper Maxwell_shear_label_lower
  Maxwell_shear_wire_upper Maxwell_shear_wire_lower)

alias RMaxwell.D_dial := RMaxwell_D_dial
alias RMaxwell.D_self := RMaxwell_D_self
alias RMaxwell.dist_dial := RMaxwell_dist_dial
alias RMaxwell.normalizedLow_self := RMaxwell_normalizedLow_self
alias RMaxwell.normalizedHigh_self := RMaxwell_normalizedHigh_self
alias RMaxwell.lowOut_dial := RMaxwell_lowOut_dial
alias RMaxwell.lipschitz := RMaxwell_lipschitz
alias RMaxwell.shear_act_upper := RMaxwell_shear_act_upper
alias RMaxwell.shear_act_lower := RMaxwell_shear_act_lower
alias Maxwell.lipschitz := Maxwell_lipschitz
alias Maxwell.shear_label_upper := Maxwell_shear_label_upper
alias Maxwell.shear_label_lower := Maxwell_shear_label_lower
alias Maxwell.shear_wire_upper := Maxwell_shear_wire_upper
alias Maxwell.shear_wire_lower := Maxwell_shear_wire_lower

class SpeedFacts : Prop where
  maxwellDialLaw : MaxwellDialLaw
  rMaxwellSpeedLaw : RMaxwellSpeedLaw
  maxwellSpeedLaw : MaxwellSpeedLaw

attribute [instance] SpeedFacts.maxwellDialLaw SpeedFacts.rMaxwellSpeedLaw
  SpeedFacts.maxwellSpeedLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
