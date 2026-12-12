module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SwitchCalculations
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplatePresentations
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireLaw
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdRealization
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.BinaryTag
import OAI.NumberTheory.Transcendence.Schanuel.Proof
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.GateStabilityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Strike.ThreeVolumesProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PresentationLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PresentationLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PresentationLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.TabletCalculus.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Quotation.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdSwitchLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdSwitchLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdSwitchLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PresentationLaws.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SwitchLimit.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdSwitchLaws.holds)
