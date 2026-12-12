module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Dial, sign — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

class DialLaw : Prop where
  dial_zero [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (x : StateSpace A t ι) : x.dial 0 = x
  dial_add [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (s r : ℝ) (x : StateSpace A t ι) : x.dial (s+r) = (x.dial r).dial s
  isometry_dial [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (s : ℝ) : Isometry (dial s : StateSpace A t ι → _)
  wMap_dial [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (s : ℝ) : WMap (dial s : StateSpace A t ι → _)
  continuous_dial [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι] :
    Continuous (fun p : ℝ × StateSpace A t ι => p.2.dial p.1)
  localized_dial [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (s : ℝ) {x : StateSpace A t ι} (hx : x.Localized) :
    (x.dial s).Localized
  length_dial [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (s : ℝ) {x : StateSpace A t ι} (hx : x.Localized) :
    (x.dial s).length = x.length - Nat.card ι * t.width * s
  dial_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (s : ℝ) (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).dial s = (x.dial s).tensor (y.dial s)
  dial_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (s : ℝ) (e : ι ≃ κ) (x : StateSpace A t ι) :
    (x.reindex e).dial s = (x.dial s).reindex e
  dial_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (s : ℝ) (x : κ → StateSpace A t ι) :
    (pile x).dial s = pile (fun i => (x i).dial s)

  tails_tick [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {a : Bond} {s : Tail} {j : ℤ} {x : StateSpace A t ι} (hx : x.Tails a s j)
      (k : ℤ) :
    (x.dial (Real.log (tick k))).Tails a s (j+k)

class SignLaw : Prop where
  act_dial [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (s : ℝ) (x : StateSpace A t ι) :
    (x.dial s).act g = (x.act g).dial s
  restrict_neg_one [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (x : StateSpace A t ι) (B : DigitBand ι) :
    (x.act (-1)).restrict B = run (Equiv.neg _) (x.restrict B)

class DialCloseLaw : Prop where
  dial_close [Digit] {ι : Type} [Finite ι] (w : ℝ) (a : Bond) (K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ {s : ℝ}, |s| ≤ K * max 1 S → (x.dial s).Close b S

export DialLaw (dial_zero dial_add isometry_dial wMap_dial continuous_dial localized_dial
  length_dial dial_tensor dial_reindex dial_pile tails_tick)
export SignLaw (act_dial restrict_neg_one)
export DialCloseLaw (dial_close)

class DialFacts : Prop where
  dialLaw : DialLaw
  signLaw : SignLaw
  dialCloseLaw : DialCloseLaw

attribute [instance] DialFacts.dialLaw DialFacts.signLaw DialFacts.dialCloseLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
