module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.GridBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThermalBatch

/-!
# H norm

*Arithmetic estimates* H: profile estimate (= ProfileBounds) at any such weighting and
marking.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Arena LimitStates

def HodgeNormEstimate : Prop :=
  ∀ [Digit] [Arena.Facts] [OriginalSpaceLaws]
    {α : Type} (Z : ThermalSequence α)
    {N : ℕ} {t : Therm} {W : Square Z.B t} (_ : GridBounds Z.K N W)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} (_ : P.Punctured)
    {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I} {E : ArchChart b}
    (_ : E.Plays N),
    E.Stamped W ∧ ProfileBounds Z.K t (E.deposit W)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
