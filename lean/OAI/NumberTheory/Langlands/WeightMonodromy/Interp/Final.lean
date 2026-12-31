module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.API
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.TravelProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Steer
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Weak
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.PilotProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.CornerClosure
import OAI.NumberTheory.Langlands.EN.Predict.PredictProof
import OAI.ArithmeticGeometry.Langlands.Pack.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Armed.ArmedFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Spill
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Final
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.GlueClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.ForbidClosure

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open ArithmeticGeometry.Langlands

open scoped Period.Canonical

open GaloisReciprocity Tiles

public theorem interpolate : Interpolate := by
  let := EN.Predict.prediction
  let := EN.Predict.information_bound
  let := cornerAPI
  let := Sweep.obstruction_api pressure
  let := Sweep.helm
  exact interpolate_of Pack.spillArithmetic
    (travel_of_armed Armed.proved pressure)
    (ASC.spill (ASC.elevator ASC.Rotor.final) ASC.forbid)
    (tight_of_trial Armed.proved wideTrial)
    (shallow_of_trial Armed.proved wideTrial)

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
