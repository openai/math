module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Separate

/-!
# Wrong tails
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace

open Filter

class TailMismatchLaw : Prop where
  wrong_tail [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι] [Nonempty ι]
      {t' : Therm} (h : t.l ≠ t'.l ∧ t.u ≠ t'.u)
      {x : AmbientSpace A t ι} (hx : x.Lives) (side : Tail) (j : ℤ) (ε : ℝ) :
    ∀ᶠ n in atTop, ¬ (radial n).Split t' side j (x.rho n) ε

end OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace
