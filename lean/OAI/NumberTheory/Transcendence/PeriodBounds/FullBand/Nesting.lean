module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Stability
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BaseChange
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.WindowMetrics

/-!
# Zooming in

*Arithmetic estimates* §E8: restricting in stages agrees (in macroscopic order) with restricting
at once; also if we restrict via full bands.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter LimitStates
open scoped Alphabet

namespace FullBand

class Nesting : Prop extends Core where
  crop_proxy [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {I : Type} [Finite I]
      {t : Therm} {x : StateSpace A t I} {p} (h : x.Proxy p) :
    ∃ b : Bond, ∀ n J (h : J ≤ radial n), dist (DigitBand.crop h (p n)) (x.restrict J) ≤ b.fee n

  window_fullIn [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm} {I : Type} [Finite I]
      (a : FullBand B t I) (u) (J : α → DigitBand I) :
    (a.fullIn u).window (fun p => J p.1) = (a.restrict J).deeper u

  window_restrict [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm} {I : Type} [Finite I]
      (a : FullBand B t I) {J K : α → DigitBand I} (h : J ≤ᶠ[B.U] K) :
    (a.restrict K).window J = a.restrict J

export Nesting (window_fullIn window_restrict)

end FullBand

namespace StateSpace.Proxy
export FullBand.Nesting (crop_proxy)
end StateSpace.Proxy

variable [Digit] {α : Type} {B : Batch α} {t : Therm} {I : Type} [Finite I]

lemma LimitStates.Batch.deepIn_radial (B : Batch α) (u) (J : α → DigitBand I) :
    ∀ᶠ (p : α × ℕ) in (B.deepIn u).U, J p.1 ≤ radial p.2 :=
  u.via_limit B.U <| Eventually.of_forall fun i => (J i).eventually_radial

namespace FullBand

variable [Nesting] [B.VanishingBatch]

lemma pane_fullIn (a : FullBand B t I) (u) (K : α → Region) :
    (a.fullIn u).pane (fun p => K p.1) = (a.onBand K).deeper u :=
  a.window_fullIn u (fun i => (K i).all I)

lemma pane_onBand (a : FullBand B t I) {J K : α → Region} (h : J ≤ᶠ[B.U] K) :
    (a.onBand K).pane J = a.onBand J :=
  a.window_restrict (h.mono fun _ e _ => e)

lemma bits_restrict (a : FullBand B t I) (X : α → DigitBand I) (c : α → I → ℤ) :
    (a.restrict X).lowBits (fun i => (X i).low (c i)) =
      a.restrict (fun i => (X i).low (c i)) ∧
    (a.restrict X).highBits (fun i => (X i).high (c i)) =
      a.restrict (fun i => (X i).high (c i)) :=
  ⟨by
    rw [← Obj.window_low, window_restrict]
    exact Eventually.of_forall fun _ => DigitBand.low_le _ _,
  by
    rw [← Obj.window_high, window_restrict]
    exact Eventually.of_forall fun _ => DigitBand.high_le _ _⟩

lemma cut_restrict (a : FullBand B t I) (X : α → DigitBand I) (c : α → I → ℤ) :
    (a.restrict X).gradeQ (fun i => ((X i).cut (c i)).split) =
      a.restrict (fun i => (X i).low (c i)) ∧
    (a.restrict X).gradeK (fun i => ((X i).cut (c i)).split) =
      a.restrict (fun i => (X i).high (c i)) := by
  rw [← Obj.lowBits_grade, ← Obj.highBits_grade]
  exact a.bits_restrict X c

end FullBand

namespace LimitStates

open Classical in
def Raw.window {X : α → DigitBand I} (Y : α → DigitBand I)
    (x : Raw B (fun i => Labels (X i))) : Raw B (fun i => Labels (Y i)) :=
  fun i => if h : Y i ≤ X i then DigitBand.crop h (x i) else (B.arena i).anchor _ 0

lemma Raw.window_apply {X : α → DigitBand I} (Y : α → DigitBand I)
    (x : Raw B (fun i => Labels (X i))) (i) (h : Y i ≤ X i) :
    x.window Y i = DigitBand.crop h (x i) := dite_eq_left h

variable [Arena.Facts] {X Y : α → DigitBand I}

lemma Raw.Shows.window_shows {x : Raw B (fun i => Labels (X i))} {a}
    (hx : x.Shows a) (h : Y ≤ᶠ[B.U] X) : (x.window Y).Shows (a.window Y) :=
  hx.window (h.mono fun _ hi => ⟨hi, window_apply ..⟩)

lemma Obj.pull_window {β : Type} {V : Ultrafilter β} (r : RK B.U V)
    (h : Y ≤ᶠ[B.U] X) (a : Obj B (fun i => Labels (X i))) :
    (a.window Y).pull r = (a.pull r).window (fun i => Y (r.f i)) :=
  ((a.shows.window_shows h).pull r).eq.symm.trans
    ((a.shows.pull r).window_shows (r.tendsto.eventually h)).eq

lemma Obj.deeper_window (u) (h : Y ≤ᶠ[B.U] X) (a : Obj B (fun i => Labels (X i))) :
    (a.window Y).deeper u = (a.deeper u).window (fun p => Y p.1) :=
  a.pull_window _ h

end LimitStates

end OAI.NumberTheory.Transcendence.PeriodBounds
