module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomains
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ShiftedGrids
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.TorusGrids
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.FrameOrder
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.HoleRemoval
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MeshEstimates

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Archipelago.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Archipelago :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.holeRemoval_holds

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Grids.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Grids :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.grids_holds

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.TorusGridLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.TorusGridLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.torusGridLaws_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Grids.holds)
