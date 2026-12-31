module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Look

import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas

/-! # Common imports for performance closures

-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Spring

public theorem cast : CastLaw := by
  exact haveCastLaw

public theorem canvas : CanvasLaw := by
  exact haveCanvasLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Spring
