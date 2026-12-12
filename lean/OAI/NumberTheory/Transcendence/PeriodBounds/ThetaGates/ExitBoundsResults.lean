module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.JointExits
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeHolesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomainsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitEstimateProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ArithmeticCorrectionsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.TorusGridsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitEstimate.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitEstimate :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.exitEstimate_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Perron.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Sail.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Brownian.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeExcursions.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeExitEstimate.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Ledger.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Ledger :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.jointExitBounds_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Fleet.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitEstimate.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformLatticeExcursions.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Perron.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Brownian.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Sail.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Archipelago.holds)
