module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Edge.EdgeCrossing
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Quilt

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open ArithmeticIntersections Arith Supply Solo Single DG _root_.CategoryTheory

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Db.Law]

open Edge

/-- Crossing certificates for single steps. For any nonempty finite chain, combine
using `Edge.Crossing.trans`. -/
structure Edgeway (W : Palace S) (r : Wall.Reservoir) (D : Daylight S) : Prop where
  bud {I : Type} {U : UFrame I} {H : Station W U} {C} (h : H.Serves D r C)
      {G F} (R : Rose H.θ G F) (left : H.p.Thin G H.G) (right : H.p.Thin F H.F)
      {c : Seal.Mode} (up : c.up) :
    Crossing D r C c (node (H.bud R)) (node H)
      (H.petalEntry c G H.G) (H.petalEntry c F H.F)
  repad {I : Type} {U : UFrame I} {H : Station W U} {C} (h : H.Serves D r C)
      {i q} (b : H.Border i) (served : (H.repad i q).Serves D r C)
      {c : Seal.Mode} (up : c.up) :
    Crossing D r C c (node (H.repad i q)) (node H)
      (H.approach i c H.G) (H.approach i c H.F)
  identity {I : Type} {U : UFrame I} {H : Station W U} {C} (h : H.Serves D r C)
      (c : Seal.Mode) {B : Face} (slot : B = H.F ∨ B = H.G) :
    H.petalEntry c B B = 𝟙 _

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
