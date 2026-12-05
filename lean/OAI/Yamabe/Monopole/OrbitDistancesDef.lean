module

public import OAI.Yamabe.Monopole.AlmostKahlerAdaptedDef
public import OAI.Yamabe.Monopole.ChiralAction
public import OAI.Yamabe.Monopole.OrbitSets

namespace OAI

/-! Distances to calibrated orbits. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A combined lift of the chosen adaptation. -/
def lift (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) : SpinGaugeGroup :=
  SpinGaugeGroup.split (a.adapt θ)

/-- Distance to the regular orbit in adapted coordinates. -/
def distRegularOrbit (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) (v : Spinor) : ℝ :=
  Spinor.distRegularOrbit (SpinGaugeGroup.pos (a.lift θ)⁻¹ v)

/-- Distance to the union of the three orbits in adapted coordinates. -/
def distCalibratedOrbits (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) (v : Spinor) : ℝ :=
  Spinor.distCalibratedOrbits (SpinGaugeGroup.pos (a.lift θ)⁻¹ v)

end Yamabe.Monopole.TwistedAlmostKahler

end

end OAI
