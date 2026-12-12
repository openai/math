module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Base
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Some more §E.1 statements
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open Filter Topology

class CoreBoundFacts : Prop where
  increment [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} {a : Bond} {S : ℝ} (h : x.Close a S)
      {n} (hn : a.Ready S n) :
    let f := DigitBand.grow t (radial_mono (Nat.le_succ n)) (x.rho n)
    (radial (n+1)).len t f = (radial n).len t (x.rho n) ∧
    |A.length f - A.length (x.rho (n+1))| ≤
      (√(2 * Nat.card ι * Real.log Digit.val) * 4) * √(n+1 : ℝ) * a.fee n
  length_of_reps [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} (h : x.Localized)
      (f : (n : ℕ) → A (box ι n)) (b : Bond) (d : ∀ᶠ n in atTop,
        dist x.val (AmbientSpace.embed t (f n)) ≤ b.fee n) :
    Tendsto (fun n => (radial n).len t (f n)) atTop (𝓝 x.length)
  uniform_continuity [Digit] {ι : Type} [Finite ι] (a : Bond) (S : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {x y : StateSpace A t ι},
      x.Close a S → y.Close a S → dist x y < δ → |x.length - y.length| < ε
  both_tails [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} {a : Bond} {S : ℝ} (h : x.Close a S) :
    ∃ j : ℕ, (j:ℝ) ≤ (a.delay + 1) * max 1 S ∧
      x.Tails a .low (-(j:ℤ)) ∧ x.Tails a .high j

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
