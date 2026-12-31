module

public import OAI.NumberTheory.Langlands.Price.FrameAPI
import OAI.NumberTheory.Langlands.Price.FrameMain
import OAI.NumberTheory.Langlands.Price.DeformationClosure
import OAI.NumberTheory.Langlands.Price.RelationClosure
import OAI.NumberTheory.Langlands.Price.LinearClosure

namespace OAI.NumberTheory.Langlands.Price

public theorem frameAPI_closed : FrameAPI := by
  exact @proveFrame deformation_closed inferInstance relationAPI_closed

end OAI.NumberTheory.Langlands.Price
