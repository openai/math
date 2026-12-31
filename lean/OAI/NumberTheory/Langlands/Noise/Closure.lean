module

public import OAI.NumberTheory.Langlands.Noise.Price
import OAI.NumberTheory.Langlands.Noise.Pulse.PriceProof
import OAI.NumberTheory.Langlands.Noise.LatticeFinish
import OAI.NumberTheory.Langlands.Noise.CalibrateFinish
import OAI.NumberTheory.Langlands.Noise.ChannelClosure
import OAI.NumberTheory.Langlands.EN.PredictionClosure

namespace OAI.NumberTheory.Langlands.Noise

public theorem thermal : Thermal := by
  let := channels
  exact thermal_of_clouds clouds

public theorem scalarPrices : ScalarPrices := by
  let := thermal
  let := EN.predictionResults
  exact Pulse.prices

end OAI.NumberTheory.Langlands.Noise
