module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Unary
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Thermostat
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Site.Sides

/-!
# Toward physical activation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
open Filter

open ArithmeticIntersections Arith Supply Solo Wall
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I : Type} {U : UFrame I} (H : Station W U)

variable {H} {D : Daylight S} {r : Reservoir}
variable {c : Seal.Mode} {C : Worth.Patch S}
local notation "T" => H.table c C

private lemma Site.light (h : H.Site D r) (b : Bool) :
    ((H.θ.site H.t).side b).light (T).s = S.clock.totalDim := by
  rw [Face.light, (h.gate_side b).slots, Finset.sum_singleton]

private lemma Serves.minted (h : H.Serves D r C) (ok : (T).OK) :
    Medallion.Minted (f := H.star) (T).buttons (T).s H.σ H.a H.recipe (T).fee where
  ready := ok.ready
  inert := ok.inert
  sound := ok.sound
  pos := ok.aperture
  act := h.bond.active
  good := Medallion.changeGood (f := H.star) (m := H.recd) (r := H.recipe)
    (σ := H.σ) (fee := fun q Ω => Almanac.budget (H.P.fee H.t H.θ 1 q) (C.crop Ω))
    h.bond.good (fun q _ _ => by
      rw [Almanac.budget, H.plans.dial H.P q, mul_comm]
      rfl)
  punch := ⟨H.σ.Wide, h.punch, fun _ w => w⟩

variable [Morning W] [W.Installed] [Thermostat W]

private lemma Endorsed.table_ok (h : H.Endorsed D r C) (up : c.up) : (T).OK := by
  have good := H.plans.good H.P h.fair.harmonious h.scene
  have d := good.2.dim
  rw [Rise.dim, Fintype.card_unit, mul_one] at d
  have v := Thermostat.rank h.viable (h.rank_side false) (h.gate_side false).slots
  exact {
    ci := h.ci
    inert := (Morning.bright H.p h.attained).inert
    ready := h.bond.ready
    up := up
    sound := h.bond.sound
    aperture := h.range_a.1
    pos := good.1
    rates := good.2
    area := C.area_nonneg
    lightX := (h.light (c := c) (C := C) true).trans d
    lightY := (h.light (c := c) (C := C) false).trans d
    calories := H.table_calories c C v }

variable [Solo.Desk W] [Gusts W]

lemma Serves.activated {X} {j : Census}
    (h : H.Serves D r C)
    (cx : H.Clear D r true X) (yes : ∃ Y, H.Clear D r false Y)
    (up : c.up)
    (port : Port W D r j)
    (broker : Stay.Commission W r D)
    (pg : Sponge.Bonfire (H.recd.station U H.θ.pair.face) H.recipe H.σ C.area H.κ) :
    (H.sky c C D r X).Activated := by
  have ok := h.table_ok up
  have cool := H.sky_cool c C port ok h.viable h.range_a (h.rank_side true) (h.rank_side false)
    (h.light (c := c) (C := C) false) X cx yes
  exact {
    toCool := cool
    minted := h.minted ok
    coined := fun hy => (h.mixed broker cool cx hy).1
    cap := fun _ hy => (h.mixed broker cool cx hy).2
    area_add := C.area_maskAdd
    bonfire := pg }

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
