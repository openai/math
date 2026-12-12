module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action

/-!
# Digit shifts (additional for E padGL)

Distance tests pin shifts of all digits against arbitrary ambient stages,
as well as on canonical restrictions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

abbrev tickDiag [Digit] {ι : Type} [DecidableEq ι] (c : ι → ℤ) :=
  Matrix.diagonal fun i => tick (c i)

class TickFacts : Prop where
  restrict_ticks [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (c : ι → ℤ) (B : DigitBand ι) (x : StateSpace A t ι) :
    (x.act (Matrix.diagonal (fun i => tick (c i)))).restrict (B.shift c) =
      run (B.slide c).toEquiv (x.restrict B)
  ticks_step [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (c : ι → ℤ) (x : StateSpace A t ι) (d : ι → ℤ) :
    dist (x.act (Matrix.diagonal (fun i => tick (c i)))).val (AmbientSpace.steps A t (d+c)) =
      dist x.val (AmbientSpace.steps A t d)
  dist_stage [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (c : ι → ℤ) (x : StateSpace A t ι) {B : DigitBand ι} (y : A (Labels B)) :
    dist (AmbientSpace.embed t (run (B.slide c).toEquiv y)) (x.act (tickDiag c)).val =
      dist (AmbientSpace.embed t y) x.val

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
