module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PrescribedLifts
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.WindowPackets
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericEtaleProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PacketBridge.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PacketBridge :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PacketBridge.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericEtale.holds)
