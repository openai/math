module

public import OAI.Yamabe.PairedFillings.TorusBoundary
public import OAI.Yamabe.Manifolds.Tube.Gluing
public import OAI.Yamabe.Manifolds.Tube.Covers
public import OAI.Yamabe.Manifolds.Tube.CollarOrientation
public import OAI.Yamabe.Manifolds.TorusOrientation
public import OAI.Yamabe.TorusCap.DiskBundle.Tube
public import OAI.Yamabe.TorusCap.DiskBundle.Orientation

/-!
The collars and attaching maps required to compare two fillings.
-/

@[expose] public section

noncomputable section

namespace OAI.Yamabe

open Manifolds TorusCap

/-- Validity of a two-filling stage (topological part). The gluing agrees
exactly on the prescribed collars and gives oriented smooth excision. -/
structure PairedFillings.Compatible (a : PairedFillings) : Prop where
  exterior_oriented : a.exteriorOrientation.Regular
  oriented (p : FillingSide) : (a.orientation p).Regular
  exterior_collar : a.exteriorCollar.Regular
  covers : a.exteriorCollar.Covers
  side : a.exteriorCollar.side = .neg
  width : a.exteriorCollar.width = 1/4
  glue (p : FillingSide) : (a.glue p).Regular
  left_collar (p : FillingSide) : (a.glue p).leftTube = a.exteriorCollar
  right_collar (p : FillingSide) : (a.glue p).rightTube = DiskBundle.tube (a.slope p)
  left (p : FillingSide) : a.exteriorOrientation.PreservesOrientation (a.orientation p) (a.glue p).left
  right (p : FillingSide) : DiskBundle.orient.PreservesOrientation (a.orientation p) (a.glue p).right
  positive_exterior_collar : a.exteriorCollar.Oriented a.exteriorOrientation threeTorusOrientation
  positive_filling_collar (p : FillingSide) : (a.glue p).tube.Oriented (a.orientation p) threeTorusOrientation

end OAI.Yamabe

end

end
