module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HodgeEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CalibrationDomains
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CalibrationTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ProfileCalibration
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FilteredBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity

/-!
# H norm assembly from rank payout
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
namespace ShearCalibration

open Arena AnnularComparison

def ThermalCalibrationLaw : Prop := ∀ [Digit] [OriginalSpaceLaws], FilteredBounds Thermal

def ThermalRecoveryLaw : Prop := ∀ [Digit] [OriginalSpaceLaws], ShortRecovery Thermal

theorem rankBound_holds [Guarded] [Ideals] [Facts] (glaze : ThermalCalibrationLaw) :
    ThermalRecoveryLaw := by
  intro _ _
  exact glaze.wring

theorem rankEstimate_holds [Facts] (wr : ThermalRecoveryLaw) :
    RankTwoEstimate := by
  intro _ _
  exact wr.rankTwoEstimate

end ShearCalibration
open ShearCalibration Arena SurfaceMetric Filter

def Tonic : Prop :=
  ∀ [Digit] [Arena.Facts] [OriginalSpaceLaws]
    {α : Type} (Z : ThermalSequence α) [∀ j, (Z.B.arena j).Spry]
    {N : ℕ} {t : Therm} {W : Square Z.B t} (_ : GridBounds Z.K N W)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} (_ : P.Punctured)
    {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I} {E : ArchChart b}
    (_ : E.Plays N)
    (_ : E.Solvent Z.K t (E.deposit W) (chime I W)),
    ArchChart.Transfers Z.K (E.deposit W)

theorem tonic_norm [Plank] [Keel]
    [CyclicCoordinates.Claims] [CoverDepthLaw] [ArenaPricing] [Expo.FinitePricing]
    (coat : Coat) (liq : ExistenceOfBudgets) (wr : ThermalRecoveryLaw) (tr : Tonic) :
    HodgeNormEstimate := by
  intro _ _ _ α Z N t W c T _ P hp I _ _ b E h
  have spry (j) : (Z.B.arena j).Spry := inferInstanceAs (Z.fuel j).A.Spry
  have sol := liq Z.trace c hp.smallArea h
  obtain ⟨s,g⟩ := c.1
  exact ⟨coat c h, ArchChart.resolution Z.trace hp.stands hp h g.width sol.caps
    (sol.endorses wr (Eventually.of_forall fun j => ⟨inferInstance, thermal Z j⟩) hp)
    (tr Z c hp h sol)⟩

theorem hodgeNormEstimate_holds [Plank] [Keel] [Hoist] [Hull] [ScalarTest.{1}] [H6Bound]
    [CyclicCoordinates.Claims] [CoverDepthLaw] [ArenaPricing] [Expo.FinitePricing]
    (coat : Coat) (liq : ExistenceOfBudgets) (wr : ThermalRecoveryLaw) :
    HodgeNormEstimate := by
  apply tonic_norm coat liq wr
  intro _ _ _ α Z _ N t W c T _ P hp I _ _ b E h sol
  exact sol.transfers hp

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
