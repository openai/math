module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Tail estimates (*Arithmetic estimates* §E.5) — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

class TailEstimateLaw : Prop where
  tail_estimates [Digit] {ι : Type} [Finite ι] (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ (j : ℤ) (x y : StateSpace A t ι),
      ((x.Tails a .high j ∨ y.Tails a .high j) → (x.highOut y).Tails b .high j) ∧
      (x.Tails a .high j → y.Tails a .high j → (x.lowOut y).Tails b .high j) ∧
      ((x.Tails a .low j ∨ y.Tails a .low j) → (x.lowOut y).Tails b .low j) ∧
      (x.Tails a .low j → y.Tails a .low j → (x.highOut y).Tails b .low j)
  tail_estimates_slice [Digit] {ι : Type} [Finite ι] (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ (j : ℤ) (x : StateSpace A t ι) (s : t.Span),
      (x.Tails a .high j → (x.sliceHigh s).Tails b .high j) ∧
      (x.Tails a .low j → (x.sliceLow s).Tails b .low j)
  clamp_bounds [Digit] {ι : Type} [Finite ι] (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} (x : StateSpace A t ι) {l h : StateSpace A t ι}, l.Close a S → h.Close a S →
        ((x.highOut l).lowOut h).Close b S ∧
        ((l.highOut x).lowOut h).Close b S ∧
        (h.lowOut (x.highOut l)).Close b S ∧
        (h.lowOut (l.highOut x)).Close b S

export TailEstimateLaw (tail_estimates tail_estimates_slice clamp_bounds)

class TailEstimateFacts : Prop where
  tailEstimateLaw : TailEstimateLaw

attribute [instance] TailEstimateFacts.tailEstimateLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
