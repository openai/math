module

public import OAI.NumberTheory.Langlands.Price.VertexQuiver.VertexAPI
import OAI.NumberTheory.Langlands.Price.DeformationClosure
import OAI.NumberTheory.Langlands.Price.VertexQuiver

namespace OAI.NumberTheory.Langlands.Price

public theorem vertexQuiver_closed : VertexQuiver := @vertexQuiver deformation_closed

end OAI.NumberTheory.Langlands.Price
