module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pinboard
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Pearl
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Enamel

/-!
# Global glaze
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {W : WireSys B.N}

open Fabric

namespace Foundry

open Transverse

variable (g)

abbrev unbaked (t : Tray) := g.furnace.mill t.badgeZoom

abbrev back := Furnace.pads g.battery

abbrev chip (t : Tray) (c : Cell Badge) : Palette (((g.mill t).cell c).col) :=
  colors (g.unbaked t) g.back g.rank c

abbrev tooth (w : Sigils) :
    Saw ((B.lib S).v w).op.op (g.ribbon.v w).op :=
  g.pinSaw w

def pinFlag (w : Sigils) : InChain (g.coin w) where
  mem := In (g.tooth w)
  comparable := In.comparable (g.tooth w)

def glass : g.costumer.Glaze where
  pages t A := g.pinFlag (Badges.withZoom A t.badgeZoom)
  columns t c := {
    mem := (g.chip t c).Out
    comparable := Palette.Out.comparable (g.chip t c)
  }

end Foundry

end OAI.NumberTheory.Langlands.LatticeModifications
