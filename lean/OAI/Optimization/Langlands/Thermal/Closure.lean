module

public import OAI.Optimization.Langlands.Thermal.Packing
import OAI.Optimization.Langlands.Thermal.Games
import OAI.Optimization.Langlands.Thermal.Motion
import OAI.Optimization.Langlands.Thermal.Envelope

universe u

namespace OAI.Optimization.Langlands.Thermal

public theorem packing : Packing.{u} := by
  exact packing_of_dynamics game_theorem dynamicsTheorem collisionTheorem

end OAI.Optimization.Langlands.Thermal
