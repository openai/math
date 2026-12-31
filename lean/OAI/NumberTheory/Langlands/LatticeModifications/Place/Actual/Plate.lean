module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Tailor
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Shutter
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.LanderPlate
public import OAI.NumberTheory.Langlands.LatticeModifications.Regulator

/-!
# Actual plate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

open Lander
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
variable {d : Podium B} {p : Nat.Primes}

variable {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Actual
variable (m : Actual B p)

structure Polished : Prop where
  full : m.R.Full
  back : m.R.Back

/-- A Script specific to `S` and the Actual Outpost. -/
abbrev script (S : FieldSetup F) := B.script S m.outpost.sys

abbrev issuer (h : m.Polished) := m.toPodium.fullIssuer h.full

abbrev costume (h : m.Polished) (s : g.Shop) : Costume g.costumer (m.script S) :=
  (m.issuer h).costume s

variable [VelocityKit.{0}]

def ask (t : Terrain l y) : (m.script S).Request where
  agenda := Tender.agenda (Terrain.tender m.outpost t)
  scale := (B.fuel S).regulator t.sched

def plate (h : m.Polished) (s : g.Shop) (l : S.Scope p) :
    Plate l g.costumer (m.script S) where
  actor := m.costume h s
  win := m.toPodium.window h.back
  ask := m.ask

end Actual
end OAI.NumberTheory.Langlands.LatticeModifications.Place
