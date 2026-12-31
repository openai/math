module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Serves
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Opening
public import OAI.NumberTheory.Langlands.LatticeModifications.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Stairs
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky.Issued

/-!
# Epoch tickets at a licensed station
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza
open Filter

open ArithmeticIntersections Arith Supply Solo Wall
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [DG.Db.Law]

structure Capsule (W : Palace S) (r : Reservoir) (D : Daylight S) : Prop where
  opens {I : Type} {U : UFrame I} (H : Station W U) :
    H.Prepared D r → H.Ticketed → H.Open D r
  loft {I : Type} {U : UFrame I} (H : Station W U) (b : Bool) (x : H.Pulse) :
    H.Site D r → H.Clear D r b x →
    ∃ fare, H.p.Loft ((H.θ.site H.t).side b) x.o H.a fare
  issued {I : Type} {U : UFrame I} (H : Station W U)
    (c : Seal.Mode) (C : Worth.Patch S) (X : H.Pulse) :
    H.Serves D r C → H.Clear D r true X → (∃ Y, H.Clear D r false Y) → c.up →
    (H.sky c C D r X).Issued


end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
