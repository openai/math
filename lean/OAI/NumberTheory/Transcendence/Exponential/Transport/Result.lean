module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Statement
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Reduction
public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopReady
public import OAI.NumberTheory.Transcendence.Exponential.Transport.PeakReady

/-! # EP thm:transport: assembly -/

namespace OAI.NumberTheory.Transcendence.Exponential.Transport

public theorem TransportTheorem.assemblyStep
    [Arith.FiniteTransfer] [Arith.HybridTransfer]
    (t : MixedTate.CurveType) (core : Transfer)
    (loop : LoopReady) (peak : PeakReady) :
    TransportTheorem := by
  intro K _ p _ ρ ι _ _ X h
  refine transport_of_primitive t core ?_ h
  rintro κ _ _ Y (hy|hy)
  · exact ⟨(loop Y _ hy).1, (loop Y _ hy).2.2⟩
  · exact ⟨(peak Y _ hy).1, (peak Y _ hy).2.2⟩

end OAI.NumberTheory.Transcendence.Exponential.Transport
