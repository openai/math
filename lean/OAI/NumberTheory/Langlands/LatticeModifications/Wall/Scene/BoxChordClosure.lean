module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BoxChordAPI.BoxChord
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.ChordMotion
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionProof

/-! Closure of BoxChord API. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

public theorem boxChordAPITheorem : BoxChordAPI := by
  have := motionAPI
  exact boxChordAPI buttonAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
