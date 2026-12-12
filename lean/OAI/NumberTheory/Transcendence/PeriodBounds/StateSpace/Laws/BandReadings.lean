module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.BandReadings

/-!
# *Arithmetic estimates* §E.2 — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

class HeatLaw : Prop where
  heats_reading [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} {Y : Type} (f : innerLabels ι R → Y) :
    Heats t (reading A t f)
  heats_step [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι] (R : ℕ) :
    Heats t (((Region.dark R).all ι).step A t 0)
  heats_body [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (R : ℕ) : StateHull {v : A (innerLabels ι R) | Heats t v}
  rawOn_reading [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} {B : DigitBand ι} (h : (Region.dark R).all ι ≤ B)
      {Y : Type} (f : innerLabels ι R → Y) :
    rawOn t (reading A t f) B = reading A t (DigitBand.focusHead h f)
  rawOn_heats [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} {B : DigitBand ι} (h : (Region.dark R).all ι ≤ B) :
    (fun v => rawOn t v B) '' {v : A (innerLabels ι R) | Heats t v} =
    diskHull {x | ∃ (Y : Type) (f : innerLabels ι R → Y), x = reading A t (DigitBand.focusHead h f)}
  lower_rawOn [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} {v : A (innerLabels ι R)} (h : Heats t v) (B : DigitBand ι) :
    Arena.Lower t.l (rawOn t v B)
  embed_rawOn [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} (v : A (innerLabels ι R)) {B : DigitBand ι}
      (h : (Region.dark R).all ι ≤ B) :
    AmbientSpace.embed t (rawOn t v B) = AmbientSpace.embed t v
  heats_dist [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} {v : A (innerLabels ι R)} (h : Heats t v) :
    dist (AmbientSpace.embed t v) (AmbientSpace.step A t ι 0) ^ 2 ≤
      t.width ^ 2 * Nat.card ι * R * Real.log Digit.val
  caps_warmOn [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} {v : A (innerLabels ι R)} (h : Heats t v) (B : DigitBand ι) :
    Arena.Caps t.l t.u (warmOn t v B)

class WarmLaw : Prop where
  localized_warm [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} {v : A (innerLabels ι R)} (h : Heats t v) :
    (warm t v).Localized
  length_warm [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} {v : A (innerLabels ι R)} (h : Heats t v) :
    (warm t v).length ≤ (AmbientSpace.embed t v).length

class WarmBoundLaw : Prop where
  warm_bounds [Digit] {ι : Type} [Finite ι]
      (w : ℝ) : ∃ a : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm},
    t.width ≤ w → ∀ {R : ℕ} {v : A (innerLabels ι R)}, Heats t v →
      (warm t v).Close a (R + 1) ∧
      ∀ {n}, a.Ready (R + 1) n →
        dist (warm t v).val (AmbientSpace.embed t (warmOn t v (radial n))) ≤ a.fee n

export HeatLaw (heats_reading heats_step heats_body rawOn_reading rawOn_heats lower_rawOn
  embed_rawOn heats_dist caps_warmOn)
export WarmLaw (localized_warm length_warm)
export WarmBoundLaw (warm_bounds)

class HeatFacts : Prop where
  heatLaw : HeatLaw

class WarmFacts : Prop extends HeatFacts where
  warmLaw : WarmLaw
  warmBoundLaw : WarmBoundLaw

attribute [instance] HeatFacts.heatLaw WarmFacts.warmLaw WarmFacts.warmBoundLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
