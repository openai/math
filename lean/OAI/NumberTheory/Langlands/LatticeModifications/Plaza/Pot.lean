module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vase
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Footprint

/-!
# Line compatibility

Palette edge, from narrower shapes on the same pad.
Along the arrows of `Vase`, the line assessments on common
widths match, preserving kernels. For pair calculations on the
shape.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open ArithmeticIntersections Arith Supply Solo Single Pair DG

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Db.Law]

structure Pot (W : Palace S) (r : Wall.Reservoir) (D : Daylight S) : Prop where
  footprint {I : Type} {U : UFrame I} {H : Station W U} {C : Worth.Patch S}
    (h : H.Serves D r C) {c : Seal.Mode} (up : c.up)
    {G F} (R : Rose H.θ G F) (vy : H.Visa c G H.G) (vx : H.Visa c F H.F)
    {e : H.spool} (y : H.Y c e) (x : H.X c e)
    (y' : (H.bud R).Y c e) (x' : (H.bud R).X c e) :
    Footprint y' x' y x (H.petalEntry c G H.G) (H.petalEntry c F H.F)
      ((H.bud R).dealAt C.area y' x') (H.dealAt C.area y x)

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
