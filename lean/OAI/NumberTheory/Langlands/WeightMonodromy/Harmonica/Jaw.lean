module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Theorem
import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Completion
import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Final
import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReadyFinal
import OAI.NumberTheory.Langlands.PNT.ClosureSharpChebotarev

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Frequency

attribute [local instance] waveReady PNT.sharpChebotarev

public theorem reconcile : DGeneral := by
  exact reconcileRestr WaveReady.restrict

public theorem target : TheoremD := by
  exact reconcile.theoremD

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
