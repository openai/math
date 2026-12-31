module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Bend
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Bend.Interpolation
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionProof

/-!
# Centered interpolation: closure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

theorem bendAPI : BendAPI := by
  have := motionAPI
  exact Bend.api buttonAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
