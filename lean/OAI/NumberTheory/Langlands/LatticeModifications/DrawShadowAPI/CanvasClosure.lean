module

public import OAI.NumberTheory.Langlands.LatticeModifications.DrawShadowAPI.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness

namespace OAI.NumberTheory.Langlands.LatticeModifications

public theorem DrawShadowAPI.proved [DG.RoofLaw] [CoinLaw] : DrawShadowAPI where
  draws h y := h.shadow y

end OAI.NumberTheory.Langlands.LatticeModifications
