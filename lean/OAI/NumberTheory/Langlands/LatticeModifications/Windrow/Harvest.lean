module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Spine
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof

/-! # Windrow, including specialization for Legacy years -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open Tale

set_option backward.isDefEq.lazyProjDelta false

public theorem api [CanvasLaw] [CastLaw] [DayLaw] : API := by
  have := PIT.Rollout.tools
  constructor
  · intro I _ _ f U F m _ _ _ h c b _ k
    have a : (Dress.plain f U F m c).Age := ⟨_,_,_,h⟩
    have u := ball.bundle a (Dress.legacy b k)
    exact ⟨u.track,u.thin,u.gesture,u.native,u.go⟩
  · exact fun _ _ _ _ => ball

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
