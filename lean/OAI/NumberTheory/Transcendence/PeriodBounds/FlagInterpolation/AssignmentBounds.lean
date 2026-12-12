module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationSeparation
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaActivation
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Activation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.StepComparison

/-!
# Uniform bounds and claim packages for Lamps

The uniform active fee given here is even independent of the
radix and the interior cap interval.

`GridAssignmentBounds` supplies the fee, requiring just specified central nodes.
`LocalAssignmentBounds` gives the assignment laws even in an abstract setting,
with a grid-speed-dependent stability threshold.
`GlobalAssignmentBounds` gives them for Hodge grids with a threshold uniform
even w.r.t. the speed exponents.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

/-- Assignment laws in the abstract setting. -/
class LocalAssignmentBounds : Prop extends Arena.Facts where
  lanterns [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    (S : Station B t) {P : PairGauge} {σ : ℕ → ℝ}
    (h : S.Pitched P σ)
    (step : (S.W.node (0, 0)).StepAt 0) :
    SimultaneousAssignments S.K S.N S.W (nonnegativeSpeed σ) S.assignedFlags

section

variable [Digit] [Arena.Facts] [OriginalSpaceLaws]

abbrev gridStation {Ω : Type} (Z : ThermalSequence Ω) {t : Therm} (N : ℕ) (W : Square Z.B t) :
    Station Z.B t := ⟨Z.K, N, W⟩

/-- Uniform stability threshold `nonnegativeSpeed (Grid.speed N)`. -/
def beam (N : ℕ) : ℝ :=
  nonnegativeSpeed (Grid.speedFor (CuspComparison.bound .unit) N)

end

/-- Uniform active fee, made positive for all inputs. -/
def etaFloor (b : ℝ) : ℝ :=
  if b < 1 then min 1 ((1 - b) / 600) else 1

lemma etaFloor_pos (b : ℝ) : 0 < etaFloor b := by
  unfold etaFloor
  split
  · rename_i h; have := sub_pos.mpr h; positivity
  · exact one_pos

lemma etaFloor_le_one (b : ℝ) : etaFloor b ≤ 1 := by
  unfold etaFloor
  split
  · exact min_le_left ..
  · exact le_rfl

/-- Uniform positive fee. -/
class GridAssignmentBounds : Prop extends Arena.Facts where
  [glass : OriginalSpaceLaws]
  covers [Digit] {Ω : Type} (Z : ThermalSequence Ω) {a : Activation Z.B} (ha : a.ActivatedSeed Z.K)
    {t : Therm} (hw : 0 < t.width) {W : Square Z.B t} (mark : a.Mark W)
    {s b : ℝ} (hs : 0 < s) (le : s ≤ b) (hb : b < 1) :
    algebraMap ℝ _ (2 * t.width * etaFloor b) ≤ hot Z.K W s

attribute [instance] GridAssignmentBounds.glass

/-- Assignment laws on Hodge grids with uniform constants. -/
class GlobalAssignmentBounds : Prop extends GridAssignmentBounds where
  lanterns [Digit] {Ω : Type} (Z : ThermalSequence Ω) {a : Activation Z.B} (ha : a.ActivatedSeed Z.K)
    {P : PairGauge} (hP : Vec.Matches P) {t : Therm} (hl : 0 < t.l) (hu : t.u < 1)
    {W : Square Z.B t} {N σ} (g : Grid.Core P Z.K N σ W) (mark : a.Mark W) :
    SimultaneousAssignments Z.K N W (beam N) (gridStation Z N W).assignedFlags

lemma Lamp.Lights.floor [Digit] [GridAssignmentBounds] {Ω : Type}
    (Z : ThermalSequence Ω) {t : Therm} {N : ℕ} {W : Square Z.B t}
    {L : Lamp Z.B t} {ξ : Splits} {C : ℝ}
    (h : Lamp.Lights Z.K N W ξ C L)
    {a : Activation Z.B} (ha : a.ActivatedSeed Z.K)
    (hw : 0 < t.width) (mark : a.Mark W)
    {b : ℝ} (le : ξ.s ≤ b) (hb : b < 1) :
    etaFloor b ≤ L.ηs := by
  have := GridAssignmentBounds.covers Z ha hw mark (ξ.pos.trans_le ξ.le) le hb
  rw [h.hot_s, (algebraMap_strictMono _).le_iff_le] at this
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * t.width)).mp this

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
