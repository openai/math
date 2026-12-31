module

public import OAI.NumberTheory.Langlands.LatticeModifications.VitalAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.VitalProof
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Listen
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TransitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RippleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BallChordClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications
universe u

public theorem vitalAPI : VitalAPI.{u} := by
  let := haveTrajectory
  let := ShellProof.shellAPI
  let := Gale.tuningAPI
  let := Wall.matchAPI
  let := Sampling.rippleAPI.{u}
  let := Capsule.beaconAPI.{u}
  exact Campaign.vitalProof Wall.Scene.ballChordAPITheorem

end OAI.NumberTheory.Langlands.LatticeModifications
