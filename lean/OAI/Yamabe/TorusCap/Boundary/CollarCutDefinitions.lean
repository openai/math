module

public import OAI.Yamabe.TorusCap.Boundary.CollarPack
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.Monopole.Pullback

namespace OAI

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Yamabe.Manifolds Yamabe.Monopole

variable {X EX : Type} [TopologicalSpace X] [Space X] [Model X EX]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX]

variable (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)

/-- Express absolute fields in tubular frame. -/
def cutConfig (z : Configuration X) : Configuration Cyl :=
  (B.bundle.pull t.embedding).actWithin 1 B.frame⁻¹ (Configuration.pullW t.embedding z t.domain) t.domain

def cutVar (v : Configuration X) : Configuration Cyl :=
  Configuration.linAct B.frame⁻¹ (Configuration.pullW t.embedding v t.domain)

/-- Express absolute fields in tubular frame and physical components. -/
def configurationLocal (z : Configuration X) : Cyl → BoundaryFiber :=
  pack ∘ cutConfig t B z

/-- Express linear field variations in tubular frame and physical components. -/
def variationLocal (v : Configuration X) : Cyl → BoundaryFiber :=
  pack ∘ cutVar t B v

def outputLocal (f : Output X) : Cyl → TangentialFiber :=
  packOut ∘ Output.act B.frame⁻¹ (f ∘ t.embedding)

def gaugeLocal (u : X → SpinGaugeGroup) (p : Cyl) : SpinGaugeGroup :=
  (B.frame p)⁻¹ * u (t p) * B.frame p

def lieLocal (ξ : X → GaugeAlgebra) : Cyl → GaugeAlgebra := B.gaugeAlgebraBundle.inTubeFrame t ξ

/-- Value of tangential components at seam. -/
def configurationPointwiseTrace (z : Configuration X) (y : Tor3) : TangentialFiber :=
    (configurationLocal t B z (0,y)).tan

def variationPointwiseTrace (v : Configuration X) (y : Tor3) : TangentialFiber :=
    (variationLocal t B v (0,y)).tan
def gaugePointwiseTrace (u : X → SpinGaugeGroup) (y : Tor3) : SpinGaugeGroup := gaugeLocal t B u (0,y)
def liePointwiseTrace (ξ : X → GaugeAlgebra) (y : Tor3) : GaugeAlgebra := lieLocal t B ξ (0,y)

/-- Import tubular-frame configuration; specified only on `t.range`. -/
def uncutConfig (z : Configuration Cyl) : Configuration X :=
  (1 : Bundle X SpinGaugeGroup).act B.bundle (B.frame ∘ t.inv) (Configuration.pull t.inv z)

end Yamabe.TorusCap.Boundary.Collar

end

end

end OAI
