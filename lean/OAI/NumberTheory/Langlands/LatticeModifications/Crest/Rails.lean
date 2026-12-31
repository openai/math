module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.ActualTag
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Gate
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sight.Light

/-!
# The Actual rig, tags and hardware

Install Actual rig at any warranted shop. Hardware in particular
requires the PointLights issuance on this Actor; compare tags using
the badge specialization identity.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open Oasis Supply Stereo

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {Fnd : Foundry B S} {s : Fnd.Shop} {p : Nat.Primes} {l : S.Scope p} {H : Fleet B.rates p}
  {m : Place.Actual B p} (h : m.Warranty s l H)

theorem faint_seal (r : (m.script S).Record) (W : ℝ) (A : Tokens) (X : B.N.op)
    (x : (look h r W A X).cut) :
    (look h r W A X).faint ((look h r W A X).seal x) =
      m.tag h.polished s l r W A x :=
  (look h r W A X).seal_badge x

theorem tag : (rig h).tag = m.tag h.polished s l := by
  funext r W A x
  exact faint_seal h r W A Fnd.battery x

theorem rig_key : (rig h).tailor.Key s :=
  h.charter.key _

theorem hardware [Serre.Available.{0}] [Lander.PrintedKit] {D : Daylight S}
    (x : KH.PointLights D m.outpost h.plate (m.tag h.polished s l)) :
    Hardware D (rig h) where
  ready := h.ready
  keyed := rig_key h
  written := Lander.PrintedKit.written (rig_key h).shiny.toReady
  exposes := rig_exposes h
  lights := by rw [tag]; exact x

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
