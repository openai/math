module

public import OAI.NumberTheory.Langlands.TraceAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.Theorem
import OAI.NumberTheory.Langlands.WeightMonodromy.RecognitionClosure
import OAI.NumberTheory.Langlands.PNT.ClosureDensity
import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.TwinClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReadyFinal
import OAI.NumberTheory.Langlands.PNT.Disc

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

theorem constituentFieldTheorem : ConstituentFieldTheorem := by
  let := waveReady
  let := PNT.discBound
  let := PNT.frobeniusDensity
  exact Trace.constituentField Trace.gram

theorem constituentTheorem : ConstituentTheorem := by
  let := waveReady
  let := PNT.discBound
  let := PNT.frobeniusDensity
  let := recognitionTheorem
  exact Trace.constituent Trace.rankJ Trace.gram

theorem labelTheorem : LabelTheorem := by
  let := PNT.frobeniusDensity
  let := recognitionTheorem
  let := constituentTheorem
  exact Trace.label

end OAI.NumberTheory.Langlands.WeightMonodromy
