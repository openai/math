module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.AdmissibleGrids
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ErrorTolerance
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationStability
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.AssignmentBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Hodge

/-!
# Hodge grids as FlagInterpolation inputs

Can use marked Grid.Core, with ThermalSequence thermal data. Including
uniformity even when allowing a non-uniform speed coefficient.
`AdmitsGridAssignment` uses `Vec.gauge`, but our laws even apply for any gauge
matching. All with interior caps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

/-- Uniform laws. -/
structure GridRestrictions [Digit] [Arena.Facts] [OriginalSpaceLaws]
    {Ω : Type} (Z : ThermalSequence Ω) (N : ℕ) {t : Therm} (W : Square Z.B t)
    (I : Type) [Fintype I] [DecidableEq I] : Prop where
  fog : (gridStation Z N W).TiltedLaw I (beam N)
  blink (X : (gridStation Z N W).AdaptedOrientations I) (T D : ℝ) (g h : Ω → Matrix I I ℂ)
    (lt : max (Grid.speed N (Nat.card I)) 0 < D)
    (f : Firm Z.B.U T X.frame) (g' : Firm Z.B.U T g) (h' : Firm Z.B.U T h)
    (e : ∀ᶠ ω in Z.B.U, ∀ i j, ‖g ω i j - h ω i j‖ ≤ Real.exp (-D * Z.K.height ω)) :
    X.total.wire g = X.total.wire h

class HodgeGridLaws : Prop extends Grid.Hodge where
  spry [Digit] {Ω : Type} (Z : ThermalSequence Ω) (i) : (Z.B.arena i).Spry
  paint [Digit] {Ω : Type} (Z : ThermalSequence Ω) (N : ℕ) (hn : 1 ≤ N)
    (t : Therm) (hw : 0 < t.width) (hl : 0 < t.l) (hu : t.u < 1) :
    ∃ W : Square Z.B t, AdmitsGridAssignment Z N W
  equip [Digit] {Ω : Type} (Z : ThermalSequence Ω) {a : Activation Z.B} (ha : a.ActivatedSeed Z.K)
    {P : PairGauge} (hP : Vec.Matches P) {t : Therm} (hl : 0 < t.l) (hu : t.u < 1)
    {N : ℕ} {σ} {W : Square Z.B t} (g : Grid.Core P Z.K N σ W) (mark : a.Mark W) :
    (gridStation Z N W).Pitched P σ ∧ (W.node (0,0)).StepAt 0 ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I], GridRestrictions Z N W I
  pass {I : Type} [Countable I] {E : I → Set ℝ} (h : ∀ i, (E i).Countable)
    {x y : ℝ} (hxy : x < y) :
    (⋃ i, E i).Countable ∧ ∃ b ∈ Set.Ioo x y, ∀ i, b ∉ E i

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
