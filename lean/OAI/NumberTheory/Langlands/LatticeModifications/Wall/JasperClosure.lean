module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Boundary
import OAI.NumberTheory.Langlands.LatticeModifications.Jasper.Climax
import OAI.NumberTheory.Langlands.LatticeModifications.Jasper.Booth.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BallChordClosure

/-!
# Jasper API activation
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem jasperAPI : JasperAPI := by
  let := motionAPI
  constructor
  intro R S F c C t h A _ s
  exact Jasper.stage Scene.ballChordAPITheorem Jasper.Booth.echo c C t h s

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
