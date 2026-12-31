module

public import OAI.NumberTheory.Langlands.Noise.Channel
import OAI.NumberTheory.Langlands.Noise.Extension
import OAI.NumberTheory.Langlands.EN.ReadingComparisonClosure

namespace OAI.NumberTheory.Langlands.Noise

public theorem channels : Channels := by
  let := EN.readingComparisonResults
  exact channels_of_reading

end OAI.NumberTheory.Langlands.Noise
