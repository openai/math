module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.BrokerSeat.Broker
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Revue
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Floor
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Punch.Landing

/-!
# Booking campaign

Assemble paid campaign for a root booking.

* `Floor`: Ground (Epoch) actual eligibility at booth Persona.
* `Companies`: hires Actual annual operator; `Press`: can transfer.
* Assembly via the earned Lease.Signal from Revue.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

open ArithmeticIntersections Arith Wall Solo Supply ArithmeticShtukas Choreo
open scoped Flume

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Flume]

open Lease

/-- Hire an Encore at the canonical Hut. -/
def Companies (W : Palace S) (D : Daylight S) : Prop :=
  ∀ P : Stay W,
    ∃ (h : P.act.Warranty W.shop P.l (W.fleet P.p))
      (sx : h.tape.Slot (W.fleet P.p)),
      Encore D (shadehut P h.polished (shade P h.polished)) sx

variable {W : Palace S} {ρ : Reservoir} {D : Daylight S} {c : Census}
variable {P : Stay W}
  {g : Rise P.l Unit}
  {t : Terrain P.l (fun _ => g.y ())}
  {θ : Tune P.l (g.y ())}
  {p : Zither.Plans g t θ}
  {v : Bool → S.FanMap}
  {o : Bool → P.seat.Opals}

omit [Reamp] in
theorem crowds
    (bal : Cambist.Floor W ρ D)
    (hh : p.Harmonious D ρ)
    (jets : p.salon.flare.Jets)
    (both : ∀ i, (P.pulp t).Punch D ρ p.pantry p.K (p.P.side i) (p.P.s.slot i) (v i) (o i))
    (h : P.act.Warranty W.shop P.l (W.fleet P.p))
    (k : Shade P h.polished)
    (sx : h.tape.Slot (W.fleet P.p)) :
    Crowds P t θ p.j h.polished k D sx o (p.harp.zoom v) := by
  intro I V w J i n b paid
  let a := b.persona sx
  have grant := bal P.toDonor g t θ p v (fun i => (P.pulp t).gift (o i))
    (b.outlook.opens hh.j_pos) hh jets both h sx Serial.indexCI
    (Rush.boothHours b.wide) a.stay a.d a.m paid.playing _ UFrame.omega_le_atTop
  exact grant

omit [Reamp] [Flume] in
theorem planner_agreement
    (stop : Port W D ρ c)
    (pol : P.act.Polished)
    (scene : P.Scene t θ p.j D)
    (hh : p.Harmonious D ρ)
    (both : ∀ i, (P.pulp t).Punch D ρ p.pantry p.K (p.P.side i) (p.P.s.slot i) (v i) (o i)) :
    Agreement P t θ p.j pol o (p.harp.zoom v) where
  hi := rfl
  stairs i := by
    have e : subface θ.pair i = p.P.side i := by cases i <;> rfl
    rw [e]
    exact ⟨_, (both i).stairs (stop _) scene.vi.toFits pol ⟨hh.pos,hh.lt⟩⟩
  apertures _ := hh.pos

variable [W.Installed] [Solo.Desk W]
variable [PIT.OpenWater] [PIT.Bare.Hand] [PIT.HarborCore]
  [AirAPI] [Cuisine.Tide.Coast] [Cuisine.Pot]

/-- Broker resolution. -/
theorem brokerSeat
    (law : Cuisine.Terminus.Whistle)
    (stop : Port W D ρ c)
    (companies : Companies W D)
    (press : Press W D)
    (bal : Cambist.Floor W ρ D) :
    BrokerSeat W ρ D := by
  intro P g t θ p v o scene hh jets both
  obtain ⟨h,sx,encore⟩ := companies P
  let k := shade P h.polished
  have agr := planner_agreement stop h.polished scene hh both
  have smooth : (p.harp.zoom v).Smooth := by
    intro i q Ω
    have : Continuous (fun b => p.harp.xi (v i) q b Ω) :=
      p.harp.continuous_xi _ _ continuous_const continuous_id
    exact this.continuousOn
  have sig : Lease.Signal P t θ p.j h.polished k D o (p.harp.zoom v) :=
    signal law scene.vi.duty scene.pos agr smooth encore (crowds bal hh jets both h k sx)
  intro I U d m r
  exact press.quarter scene agr sig

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
