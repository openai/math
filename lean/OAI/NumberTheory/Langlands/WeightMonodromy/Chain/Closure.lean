module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.FullPrice
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Construct
import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Proof
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.ConstructClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.JoinClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.MeterClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureClosure
import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.Closure
import OAI.NumberTheory.Langlands.Tensor.SheetClosure
import OAI.NumberTheory.Langlands.Bose.Closure
import OAI.NumberTheory.Langlands.Bose.NuClosure
import OAI.NumberTheory.Langlands.Bose.ScalarClosure
import OAI.NumberTheory.Langlands.EN.EmitterClosure

/-! # Closure for full-band chain price -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open EN MT Thread
open Bose Tensor

attribute [local instance]
  inputAPI opticAPI sheetAPI Penalty.Amplify.amplifyAPI
  readAPI chordAPI scalarAPI betaAPI freshAPI freshWindowAPI
  emCoreTheorem finiteAPI tapAPI shadeJoinAPI transportAPI priceAPI sensorAPI pictureAPI

set_option backward.isDefEq.respectTransparency.types false in
public theorem fullPrice
    {G : Geo finiteKit} [Control G] [Split G] {p : ℕ} [Fact p.Prime]
    {T : Thermal (Cp p)} (C : Thread.Input T G) (r : T.Rated) (Z : Zoom G) :
    FullPrice (zoomBank (makeBank C) Z) p := by
  exact prove C r Z

end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
