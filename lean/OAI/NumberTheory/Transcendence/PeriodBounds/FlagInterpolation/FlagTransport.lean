module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ThresholdBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.DiskAssignment

/-!
# Flag assignment and slides
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

class FlagMotionLaws : Prop extends GridThresholds where
  slides [Digit] {Ω : Type} (Z : ThermalSequence Ω) {a : Activation Z.B} (ha : a.ActivatedSeed Z.K)
    {P : PairGauge} (hP : Vec.Matches P) {t : Therm} (hl : 0 < t.l) (hu : t.u < 1)
    {N : ℕ} {σ} {W : Square Z.B t} (g : Grid.Core P Z.K N σ W) (mark : a.Mark W)
    {ξ} (q : Generic Z.K N W ξ) :
    ((gridStation Z N W).assignedFlags ξ).Slides Z.K N
  sample [Digit] {Ω : Type} (Z : ThermalSequence Ω) (N : ℕ) (hn : 1 ≤ N)
    (t : Therm) (hw : 0 < t.width) (hl : 0 < t.l) (hu : t.u < 1) :
    ∃ W ξ, ∃ L : Lamp Z.B t,
      L.Lights Z.K N W ξ (beam N) ∧ L.Slides Z.K N ∧ 0 < L.ηs

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
