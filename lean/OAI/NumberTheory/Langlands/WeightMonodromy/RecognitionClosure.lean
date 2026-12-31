module

public import OAI.NumberTheory.Langlands.TraceAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.Recognition
import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.PowerClosure
import OAI.NumberTheory.Langlands.FRep.LocalFrob
import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.TwinClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReadyFinal
import OAI.NumberTheory.Langlands.PNT.ClosureDensity
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.PoleClosure
import OAI.NumberTheory.Langlands.PNT.Disc

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

theorem recognitionTheorem : RecognitionTheorem := by
  let := waveReady
  let := PNT.frobeniusDensity
  let := PNT.discBound
  let := Trace.poweredTrace LT.powered
  let := FRep.indFrobAPI
  exact Trace.rankJ.recognition

end OAI.NumberTheory.Langlands.WeightMonodromy
