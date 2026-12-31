module

public import OAI.NumberTheory.Langlands.Probe.Front
import OAI.NumberTheory.Langlands.FrontKit
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.Price.DeformationClosure
import OAI.NumberTheory.Langlands.Price.FrameClosure
import OAI.NumberTheory.Langlands.Price.LinearClosure

namespace OAI.NumberTheory.Langlands.Probe

public theorem frontAPI_closed : FrontAPI := by
  exact @frontAPI Closure.wiresComparisonAPI Price.deformation_closed inferInstance Price.frameAPI_closed

end OAI.NumberTheory.Langlands.Probe
