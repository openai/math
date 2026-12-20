module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Carillon.Tap
public import OAI.NumberTheory.RankCircuits.Choir.Ignition
public import OAI.NumberTheory.RankCircuits.Crystal.Dance
public import OAI.NumberTheory.RankCircuits.Crystal.Lap
public import OAI.NumberTheory.RankCircuits.Jamb.Latch
public import OAI.NumberTheory.RankCircuits.Bourse.Trade
public import OAI.NumberTheory.RankCircuits.Bard.Injector
public import OAI.NumberTheory.RankCircuits.Bard.Clink
public import OAI.NumberTheory.RankCircuits.Dynamo.Concert
public import OAI.NumberTheory.RankCircuits.Freeze.Driver
public import OAI.NumberTheory.RankCircuits.MW.Breeze.Turntable
public import OAI.NumberTheory.RankCircuits.Bell.Vibration
public import OAI.NumberTheory.RankCircuits.Keelson.Luff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
set_option synthInstance.maxSize 4096
open Square Igneous NSA
variable [PlaceAPI] [SQ.Passage]

open Tunnel
variable [Rails]
open Igneous.Freeze

variable (z : Archive) [z.Ukulele] [z.RichHarp] [z.Printer] [z.Airtime] [z.Weld] [z.Lacquer]

/-- Delivery from activation hypotheses. -/
theorem listen [VF.Producer]
    (forte : z.Forte)
    (screen : z.Gobo (actorTag z.E) z.seed)
    (t : z.harp.Tuned z.motionPlay z.seed)
    (s : z.harp.HasStrike z.seed z.motionPlay)
    (u : z.harp.ToStrike z.seed z.motionPlay) :
    Nonempty (Flare z) := by
  obtain ⟨f,p⟩ := forte
  have b := Harp.Instrument.Carillon.mk t p z.depot
  have c : z.harp.ClearTone z.seed := b.clearTone s
  have l := z.listener b c u
  have aero : z.Aero := ⟨z.seed_engine z.trade z.injector, z.ascent_of_opaque z.opaque_of_mask⟩
  have pursuit : z.Pursuit := z.pursuit_of_warm (z.seed_warm z.trade z.injector)
  have sky : z.Sky f := ⟨aero, b.unison⟩
  obtain ⟨a,q⟩ := sky.aero.anchor
  exact deliver pursuit q ⟨c,z.clinks,q.readyPair l⟩
    (fun {R} v => HighSeas.geometry R v sky q (q.flat l v.has (by trop [v.time])))
    (MW.Breeze.turntable z) screen

end OAI.NumberTheory.RankCircuits.Archive
