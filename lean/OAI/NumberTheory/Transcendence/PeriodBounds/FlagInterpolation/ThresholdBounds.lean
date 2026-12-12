module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.HodgeInput

/-!
# SimultaneousAssignments and funding
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

structure BoundedAssignments [Digit] [Arena.Facts] [OriginalSpaceLaws] {Ω : Type}
    (Z : ThermalSequence Ω) (N : ℕ) {t : Therm} (W : Square Z.B t) : Prop
    extends SimultaneousAssignments Z.K N W (beam N) (gridStation Z N W).assignedFlags where
  stipend {ξ} (q : Generic Z.K N W ξ) {b : ℝ} (le : ξ.s ≤ b) (hb : b < 1) :
    etaFloor b ≤ ((gridStation Z N W).assignedFlags ξ).ηs

class GridThresholds : Prop extends HodgeGridLaws where
  [coast : GlobalAssignmentBounds]
  award [Digit] {Ω : Type} (Z : ThermalSequence Ω) {a : Activation Z.B} (ha : a.ActivatedSeed Z.K)
    {P : PairGauge} (hP : Vec.Matches P) {t : Therm} (hl : 0 < t.l) (hu : t.u < 1)
    {N : ℕ} {σ} {W : Square Z.B t} (g : Grid.Core P Z.K N σ W) (mark : a.Mark W) :
    BoundedAssignments Z N W
  grant [Digit] {Ω : Type} (Z : ThermalSequence Ω) {t : Therm} (hl : 0 < t.l) (hu : t.u < 1)
    {N : ℕ} {W : Square Z.B t} (p : AdmitsGridAssignment Z N W) :
    BoundedAssignments Z N W

attribute [instance] GridThresholds.coast

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
