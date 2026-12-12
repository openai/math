module

public import OAI.Yamabe.CountTransfer.FramedEquations
public import OAI.Yamabe.PairedFillings.Compatibility
public import OAI.Yamabe.TorusCap.DiskBundle.SpinEquation
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations

/-!
Compatibility of the bundles and equations under restriction to the common exterior.
-/

@[expose] public section

noncomputable section

namespace OAI.Yamabe

open Manifolds TorusCap Monopole TorusCap.Boundary TorusCap.Boundary.Collar

/-- Bundle and equation compatibility on the two-filling stage.
Piece rotation bundles and equations match by restriction; collars
are standard in chosen frames. Nothing required of clamp here. -/
structure CountTransfer.Compatible (s : CountTransfer) : Prop extends fillings :
    PairedFillings.Compatible s.toPairedFillings where
  exteriorBundle : s.exteriorBundle.Compatible s.exteriorCollar
  rotationBundle (p : FillingSide) : (s.rotationBundle p).Compatible (s.glue p).tube
  rotation_gluing (p : FillingSide) : (s.rotationGluing p).Compatible (s.glue p)
  exterior_equation : s.exteriorEquation.RegularBackground s.exteriorBundle.bundle
  filling_equation (p : FillingSide) : (s.equation p).RegularBackground (s.rotationBundle p).bundle
  orientation_exterior : s.exteriorEquation.solderForm.orient = s.exteriorOrientation
  orientation_filling (p : FillingSide) : (s.equation p).solderForm.orient = s.orientation p
  exterior_product : StandardEquation s.exteriorCollar s.exteriorBundle s.exteriorEquation
  filling_product (p : FillingSide) : StandardEquation (s.glue p).tube (s.rotationBundle p) (s.equation p)
  equation_on_exterior (p : FillingSide) : Collar.leftEq (s.glue p) (s.rotationGluing p) (s.equation p) = s.exteriorEquation
  equation_on_cap (p : FillingSide) : Collar.rightEq (s.glue p) (s.rotationGluing p) (s.equation p) = DiskBundle.equation (s.slope p)

end OAI.Yamabe

end

end
