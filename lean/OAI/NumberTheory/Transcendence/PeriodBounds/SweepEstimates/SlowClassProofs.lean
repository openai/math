module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Activation
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.GridBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ProfileCalibration
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClass
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.GridEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.PathRepresentatives
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.LengthConservationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ColumnEnergiesProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Aura.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Aura :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.slowClass_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Compass.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Season.holds)
