module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Buoy.Field
import OAI.NumberTheory.Langlands.WeightMonodromy.RecognitionClosure
import OAI.NumberTheory.Langlands.PNT.ClosureDensity

/-! Supplement: common component field. -/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Buoy

theorem common : Common :=
  @of_recognition recognitionTheorem PNT.frobeniusDensity

end OAI.NumberTheory.Langlands.WeightMonodromy.Buoy
