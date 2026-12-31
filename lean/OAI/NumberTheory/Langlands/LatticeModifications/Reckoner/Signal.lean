module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Shutter
public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Ignite
public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Slat.Screen
import OAI.NumberTheory.Langlands.Low.Door.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open scoped Ac WindowOp
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place

set_option autoImplicit false

variable [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {d : Podium B} (b : d.R.Back)

local notation "J" => d.speaker b

attribute [local instance] Podium.minusQ

theorem price (Y : d.armor.B.N) : Slat.size (J Y) = d.armor.B.rank Y :=
  (d.gate b).rank_eq Y

theorem signal {Y : d.armor.B.N} {v : Spigot Y} (h : Fire.Open d.armor.B.rank v) :
    Fire.Open Slat.size (v.map (J).toSTFun) :=
  map_open _ (price b) h

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
