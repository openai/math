module

public import OAI.NumberTheory.Langlands.Price.MultiPullAPI
public import OAI.NumberTheory.Langlands.DG.Strictify
import OAI.NumberTheory.Langlands.DG.HubSlice.HubExists
import OAI.NumberTheory.Langlands.Price.HubPull

namespace OAI.NumberTheory.Langlands.Price

open DG

public theorem proveMultiPullAPI [StrictifyLaw] : MultiPullAPI where
  hub := HubSlice.hub_exists
  pull := hubPull

end OAI.NumberTheory.Langlands.Price
