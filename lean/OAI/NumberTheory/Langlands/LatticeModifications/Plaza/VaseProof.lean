module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Pot
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.PaletteMotionAPI.PaletteMotion
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning
import OAI.NumberTheory.Langlands.LatticeModifications.Single.Rose.Rosarium
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Sprig

/-!
# License at earlier faces

Rebuild the arithmetic credentials at narrower direction palettes.
Lift the `Petal` sale credentials to this context.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open ArithmeticIntersections Arith Supply Solo Single DG

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
  {W : Palace S} {r : Wall.Reservoir} {D : Daylight S}
  [Morning W] [PetalAPI]

private theorem blooms {I : Type} {U : UFrame I} {H : Station W U}
    {C : Worth.Patch S} (h : H.Serves D r C) {c : Seal.Mode} (up : c.up) :
    (H.stall c C).PetalCache :=
  PetalAPI.bloom (h.stock (Morning.bright H.p h.attained).inert up)

theorem pot_of [PaletteMotionAPI] : Pot W r D where
  footprint h _ up _ _ R vy vx _ y x y' x' := by
    rewrite [Station.bud_deal R]
    exact PaletteMotionAPI.footprint (blooms h up)
      (R.leftPetal h.bond.sound) (R.rightPetal h.bond.sound)
      ⟨vy.admits, vy.iso⟩ ⟨vx.admits, vx.iso⟩ y x y' x'

theorem vase_of [W.Installed] [Solo.Desk W] [NarrowAPI] [MotionAPI] : Vase W r D where
  incidence {_ _ H C} h := by
    have s := h.bond.sound
    exact {
      inert := (Morning.bright H.p h.attained).inert
      age := fun ne sub =>
        (Rose.trimRank ne sub h.bond.rank).age h.viable.duty.toAwake
      booked := fun R => R.booked
      serves := fun R b => {
        toSite := R.site h.toSite b
        bond := R.bond h.bond
        punch := ((blooms h (c := .full) trivial).stock (R.leftPetal s)
          (R.rightPetal s)).punch }
      x := fun up _ _ R => (blooms h up).right (R.rightPetal s)
      y := fun up _ _ R => (blooms h up).left (R.leftPetal s)
      plays := fun up _ _ R _ y x => by
        rewrite [Station.bud_deal R]
        exact (blooms h up).plays (R.leftPetal s) (R.rightPetal s) y x
      color := fun up _ _ R vy vx _ y x y' x' _ _ hy hx hy' hx' z => by
        rewrite [Station.bud_deal R y' x']
        exact MotionAPI.color (blooms h up) (R.leftPetal s) (R.rightPetal s)
          ⟨vy.admits, vy.iso⟩ ⟨vx.admits, vx.iso⟩ y x y' x' hy hx hy' hx' z }

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
