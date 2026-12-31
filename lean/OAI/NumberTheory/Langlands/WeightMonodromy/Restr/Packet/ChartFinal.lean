module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ChartAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Capacity
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ChartProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.PitchProof
import OAI.NumberTheory.Langlands.FinPlace.PhaseValid

/-! Chart existence & capacity closure. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

public theorem chartAPI : ChartAPI := by
  have := pitchAPI
  have : OrbitLaw := ⟨fun _ v => v.phaseData_valid⟩
  exact {
    chart := lawful_chart
    capacity := fun hc => ⟨_, by linarith, chart_capacity hc⟩
  }

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
