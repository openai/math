module

public import OAI.Yamabe.Localization.CylinderEdges
public import OAI.Yamabe.CountTransfer.FramedEquations
public import OAI.Yamabe.TorusCap.DiskBundle.SpinCollar
public import OAI.Yamabe.TorusCap.DiskBundle.SpinEquation
public import OAI.Yamabe.TorusCap.Chambers.Basic
public import OAI.Yamabe.Monopole.Operator

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Localization.Seam

open Manifolds Monopole TorusCap

/-- Paired smooth solutions obeying closed (nonstrict) guards and seam test.
The cap parameter `φ` being a label at slope `p`, as well as validity of the exterior
sector `e`, are generally assumed separately. -/
structure BoundedSolutions (s : CountTransfer) (e : FramedBundle s.exterior Tor3 SpinGaugeGroup)
    (p : Slope)
    (tx : Bool) (φ θ : TorusAngles) (h : ℝ) (u v : TangentialTrace) (ρ : ℝ)
    (x : Configuration s.exterior) (y : Configuration DiskBundle) : Prop where
  smoothExterior : e.bundle.SmoothConfig ⊤ x
  solvesExterior : s.exteriorEquation.operator e.bundle x = 0
  smoothCap : (1 : Bundle DiskBundle SpinGaugeGroup).SmoothConfig ⊤ y
  solvesCap : (DiskBundle.equation p).operator 1 y = 0
  edges : BoundaryConditions tx φ θ h u v ρ s.exteriorCollar e x (DiskBundle.tube p) (DiskBundle.framedSpinBundle p φ) y
  clamp : s.clamp e.bundle x ≤ 0
  memAlcove : θ ∈ Chambers.alcove

end Yamabe.Localization.Seam

end

end

end OAI
