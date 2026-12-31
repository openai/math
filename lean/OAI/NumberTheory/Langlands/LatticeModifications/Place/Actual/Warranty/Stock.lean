module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Barrel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Theater
public import OAI.NumberTheory.Langlands.Low.Brew
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Spark
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Allow
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Stage.Light
import OAI.NumberTheory.Langlands.Low.Door.DoorGeneral
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Toast

/-!
# Supply of Tape stock
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac
open Supply Lander ArithmeticShtukas
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
variable {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [VelocityKit.{0}]

namespace Actual
variable (m : Actual B p)

variable {I : Type} {U : UFrame I} {f : Face}
  {T : I → Terrain l y} {t : Terrain l y}
  {s : g.Shop} {H : Fleet B.rates p}

namespace Warranty

open scoped WindowOp
attribute [local instance] Podium.minusQ
variable {m} [QLinear B.N]
variable (h : m.Warranty s l H)

include h

theorem ready_plate : h.plate.actor.Ready :=
  (h.charter.key (m.issuer h.polished)).shiny.toReady

theorem memo : h.tape.Memo := by
  intro a b ha hb e w _ A k
  constructor
  · exact ((h.ready_plate.agrees ha hb e).base k).down
  · have same : shade a A = shade b A :=
      Badges.withZoom_congr fun _ hi => zoom_eq ha.names hb.names e.sub (k hi)
    change HEq (m.stamp h.polished.back h.tuned (Cloud.normalize w).property (shade a A))
      (m.stamp h.polished.back h.tuned (Cloud.normalize w).property (shade b A))
    rw [same]

theorem civil : h.plate.win.Civil := m.toPodium.civil _ h.rent
theorem clear : h.plate.win.Clear := m.toPodium.clear _ h.polished.full

variable [Serre.Available.{0}] [Brew] [Low.ChurchAPI]
variable (br : m.R.Bright)

include br

theorem general : h.plate.win.General :=
  (m.gate h.polished.back).window_general h.rent.armor_supply
    (h.polished.back.bright br).center.full
    (h.polished.back.bright br).center.candle

theorem auth : h.tape.Auth H where
  costumer := h.ready.on
  member := h.member.has
  ready := h.ready_plate
  general := h.general br
  scale T := congrArg (fun q : Fuel => q.regulator T.sched) h.fuel
  spark r _ sound _ := by
    rw [← h.fuel]
    exact m.spark_good h.polished h.charter sound _
  works s o := by
    obtain ⟨_,ft,c⟩ := s.limit
    exact h.works c ft o
  paid c ft _ o he ok u :=
    h.spark_paid c ft he o (ok.mono fun _ hi => ⟨hi.1,hi.2.1⟩) u _

theorem stock : h.tape.Stock (V := m.singer) H where
  auth := h.auth br
  memo := h.memo
  member := h.member
  harp r e :=
    ⟨_, fun _ _ => m.harp_valid h.polished s h.tuned r h.ready (Cloud.normalize e) _⟩

end Warranty
end Actual
end OAI.NumberTheory.Langlands.LatticeModifications.Place
