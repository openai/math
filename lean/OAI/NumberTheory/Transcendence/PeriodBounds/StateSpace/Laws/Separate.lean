module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ambient

/-!
# Anchor and translated tails (*Arithmetic estimates* §§E.4,6) — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace AmbientSpace

class SeparateLaw : Prop where
  dist_separates [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι] [Nonempty ι]
      {t' : Therm} (h : t ≠ t')
      {x : AmbientSpace A t ι} (hx : x.Lives) {y : AmbientSpace A t' ι} (hy : y.Lives) :
    Tendsto (fun n => dist (x.rho n) (y.rho n)) atTop atTop
  anchor_separates [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι] [Nonempty ι]
      {s : ℝ} (hl : t.l < s) (hu : s < t.u)
      {x : AmbientSpace A t ι} (hx : x.Lives) :
    Tendsto (fun n => dist (x.rho n) (A.anchor _ s)) atTop atTop
  anchor_no_tails [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι] [Nonempty ι]
      {s : ℝ} (hl : t.l < s) (hu : s < t.u)
      (a : Bond) (side : Tail) (j : ℤ) :
    ¬ ∀ B : DigitBand ι, B.Tails t a side j (A.anchor _ s)

export SeparateLaw (dist_separates anchor_separates anchor_no_tails)

class SeparateFacts : Prop where
  separateLaw : SeparateLaw

attribute [instance] SeparateFacts.separateLaw

end AmbientSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
