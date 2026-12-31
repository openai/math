module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.PrizePrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Origin

/-!
# Maker authenticity with a chosen lift
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
open _root_.Filter

open ArithmeticIntersections Arith Supply Solo Wall XP
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I : Type} {U : UFrame I} (H : Station W U)

/-- Physical Maker and normal reading at the same directional
inputs. -/
structure Win (mode : Seal.Mode) (X : H.Pulse)
    (u : (H.g.shape H.g.base).Panel → H.F → ℝ)
    (χ : ((H.P.seat.years I).venue U mode H.F H.recd).C.Obj → ℂ) : Prop where
  maker v : Exchange.Glacier.Maker (H.P.seat.lights X.o I)
    U H.F H.a H.recd mode H.m v (v • χ)
  origin v : BP.Origin mode ((H.P.seat.lights X.o I).gadget U H.F H.a H.recd mode)
    H.salon.flare.maker u v (v • χ)
  credit : ∃ t, BP.Credit mode (railPath H.F)
    ((H.P.seat.lights X.o I).gadget U H.F H.a H.recd mode)
    (some (H.salon.flare.maker.correction (fun j => duo (u j) 0) (duo 0 (-1)))) t χ


end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
