module

public import OAI.NumberTheory.Langlands.Tensor.EnvelopeAPI
import OAI.NumberTheory.Langlands.Tensor.Price.Envelope
import OAI.NumberTheory.Langlands.Tensor.GaugeClosure

namespace OAI.NumberTheory.Langlands.Tensor

public theorem envelopeAPI : EnvelopeAPI := @Price.envAPI gaugeAPI

end OAI.NumberTheory.Langlands.Tensor
