module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Episode
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Beaming.Dip
public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel
public import OAI.NumberTheory.Langlands.LatticeModifications.Soaked
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateAPI

/-!
# Inputs to activate an actual kiosk
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}

namespace KH

open Terrain
variable [Serre.Available.{0}] (D : Daylight S)

/-- Activation assumptions. Uses parts of tape packing and solarium at
the actual outpost. -/
structure Permit (c : Census) (h : m.Warranty s l H) : Prop where
  basic : c.Basic
  estate : Wall.Bunker.EstateAPI l.ground
  dim : 0 < S.clock.totalDim
  warm : h.plate.Warm (H.ore S)
  wages : ∃ dimmer, h.tape.Licenses H (c.emblem l) dimmer
  beaming : D.Beaming c
  bright : m.outpost.Bright l D
  prismatic {y} {I : Type} {U : UFrame I} {T : I → Terrain l y} {t z A} :
    (land T t z).Valid U A →
    (land T t z).Prismatic U A (cap m.outpost T t z A)
  settles {I : Type} {U : UFrame I} {y} {T : I → Terrain l y} {t z A j}
      {φ : Fleck (fun i => (T i).venue) j} {a} :
    Fits (Badges.face A) t → D.Morn U T t z A φ a →
    ∃ hc : (cap m.outpost T t z A).Valid U, (lease m.outpost T t z A φ).Settled hc a

end KH
end OAI.NumberTheory.Langlands.LatticeModifications
