module

public import OAI.Yamabe.Polarization.Reference
public import OAI.Yamabe.Manifolds.FramedBundle.Collar

/-!
Conditions on polarizations in seam frames and their pullbacks to the two pieces of a glued
bundle.
-/

namespace OAI

public section

namespace Yamabe.Polarization

open Manifolds Monopole Index.GaugeSign

variable {L R X Y : Type} [TopologicalSpace X] [Space X]
  [TopologicalSpace L] [Space L] [TopologicalSpace R] [Space R]

/-- Symbol-compatible, with standard polarization along the seam. -/
structure StandardOnSeam (tube : Tube X Y) (e : FramedBundle X Y SpinGaugeGroup)
    (p : X → SymbolAction) : Prop extends IsPolarization e.bundle p where
  seam (y : Y) : p (tube.centralSlice y) = changeFrame (e.frame (0, y)) reference

/-- Matching polarizations on the whole domain and the pieces. -/
structure CompatibleOnGluing (g : Glue L R X Y) (b : BundleGluing L R X Y SpinGaugeGroup)
    (pl : L → SymbolAction) (pr : R → SymbolAction) (p : X → SymbolAction) : Prop where
  left : StandardOnSeam g.leftTube b.left pl
  right : StandardOnSeam g.rightTube b.right pr
  whole : StandardOnSeam g.tube b.whole p
  pullback_left (x : L) : pl x = changeFrame (b.identifyLeft x) (p (g.left x))
  pullback_right (x : R) : pr x = changeFrame (b.identifyRight x) (p (g.right x))

end Yamabe.Polarization

end

end OAI
