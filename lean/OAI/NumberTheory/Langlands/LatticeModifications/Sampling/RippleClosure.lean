module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RippleAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RippleProof
import OAI.AlgebraicGeometry.Langlands.Berk.CurveClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonClosure
import OAI.NumberTheory.Langlands.LatticeModifications.VoltageLCProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionProof

/-! Closure of Ripple API. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands

public theorem rippleAPI : RippleAPI := by
  have := Wall.motionAPI
  have := Wall.voltageLC
  have := Berk.curvesAPI
  refine rippleProof Wall.buttonAPI ?_
  intro G F
  exact (Berk.CurvesAPI.both ⟨fun _ => F.norm_constant,F.approx⟩ G.periodic).1

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
