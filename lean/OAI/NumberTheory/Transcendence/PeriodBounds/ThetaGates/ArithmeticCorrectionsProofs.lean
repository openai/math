module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ArithmeticCorrections
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DiskBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeHoles
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformShifts
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.JointExits
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PhaseDecoding
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomainsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformLatticeExcursions.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformLatticeExcursions :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.uniformLatticeExcursions_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Sail.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Perron.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeExcursions.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeExcursions :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.latticeExcursions_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformLatticeExcursions.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Sail.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformArithmeticCorrection.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformArithmeticCorrection :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Radio.phaseDecoding_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformLatticeExcursions.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ArithmeticCorrectionLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ArithmeticCorrectionLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Radio.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformArithmeticCorrection.holds)
