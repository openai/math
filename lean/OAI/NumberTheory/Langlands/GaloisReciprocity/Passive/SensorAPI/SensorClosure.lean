module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.API
import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.SensorProof
import OAI.NumberTheory.Langlands.EN.EmitterClosure
import OAI.NumberTheory.Langlands.Digit.Closure

/-!
# Closure of the passive sensor API
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Passive

theorem SensorAPI.proved : SensorAPI := by
  let := EN.emMetricTheorem
  let := Digit.api
  apply sensorAPI
  intros
  infer_instance

end OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
