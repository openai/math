module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Petal
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Serves
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Deal

/-!
# Stall on site

Pack the recipe of a station as a `Single.Stall`.
Use area *before* fee to have the deal of the stall
definitionally that of the station.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station

open ArithmeticIntersections Arith Solo Single
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {I : Type} {U : UFrame I}

variable (H : Station W U) (c : Seal.Mode) (C : Worth.Patch S)

abbrev stall : Stall H.star U (Anchor.Plaque S) where
  m := H.recd
  t := H.θ.pair
  σ := H.σ
  c := c
  p := H.P.seat.dials I
  s := fun _ => S.clock.totalDim
  r := H.recipe
  fee q z := C.area z * H.fee q

variable {H c C} {D : Daylight S} {r : Wall.Reservoir}

theorem Serves.stock (h : H.Serves D r C) (inert : H.star.W.Inert)
    (up : c.up) : (H.stall c C).Stock where
  inert := inert
  sound := h.bond.sound
  up := up
  ready := h.bond.ready
  active := h.bond.active
  high := h.bond.high
  good := by
    have f : (H.stall c C).fee = fun q z => H.fee q * C.area z :=
      funext fun _ => funext fun _ => mul_comm ..
    rw [f]
    exact h.bond.good
  punch := h.punch

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
