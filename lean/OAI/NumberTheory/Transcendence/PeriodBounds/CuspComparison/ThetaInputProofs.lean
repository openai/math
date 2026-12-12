module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaInput
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.HomogeneousFrames
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexResults
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.QueryActionLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.QueryActionLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.QueryActionLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ActLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.MaxwellActLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DialLaw.holds)
