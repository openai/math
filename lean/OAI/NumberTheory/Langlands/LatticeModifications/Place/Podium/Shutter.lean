module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Voucher
public import OAI.NumberTheory.Langlands.DoorWindow
public import OAI.NumberTheory.Langlands.DoorCenter
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Civil
import OAI.NumberTheory.Langlands.Low.Door.DoorCivil
import OAI.NumberTheory.Langlands.SpoolSupply

/-!
# Window of minus speakers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

variable [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
attribute [local instance] Podium.minusQ

namespace Podium
open scoped WindowOp
open Low Lander

variable (d : Podium B) (b : d.R.Back)

/-- The centred minus door. -/
abbrev gate : Door d.A.op.center (d.speaker b) := b.minus.door.center

variable (v v' : {x : ℝ // 0 < x})

abbrev locker : Locker d.armor.B := (d.gate b).locker v

abbrev pay : (d.locker b v').Pay := (d.gate b).pay v v'

/-- Window with sanitized widths. -/
def window : Window d.armor := (d.gate b).window

theorem gear_eq : (d.locker b v).gear = d.gear b v.property := rfl

theorem Rent.armor_supply {d : Podium B} (h : d.Rent) : Spigot.Supply d.armor.B.rank :=
  h.supply.ofSurj (N := d.armor.B.N) d.A.op.armorInner.incl (fun _ => rfl)
    d.A.op.armorInner.bij.2

theorem civil (h : d.Rent) : (d.window b).Civil :=
  (d.gate b).window_civil h.armor_supply

theorem clear (h : d.R.Full) : (d.window b).Clear :=
  (d.gate b).window_clear (fun {_} hd {X} => b.full h hd (X := d.A.op.decenter X))

theorem gate_pair {w} (hw : 0 < w) {X : d.A.N} (u : d.R.Cut w X) p :
    (d.gate b).Pair hw (X := d.A.op.intoCenter.F X.op) u.op p.op ↔ d.R.door.Pair hw u p :=
  b.pair hw u p

end Podium
end OAI.NumberTheory.Langlands.LatticeModifications.Place
