/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Harp.Metronome
public import OAI.NumberTheory.RankCircuits.Lantern.Still
public import OAI.NumberTheory.RankCircuits.Bard.Gate
public import OAI.NumberTheory.RankCircuits.Rocket.Launch
public import OAI.NumberTheory.RankCircuits.Mac.Takeoff
public import OAI.NumberTheory.RankCircuits.Mac.Warm
public import OAI.NumberTheory.RankCircuits.Dynamo.Exchange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Archive
open NSA Growth ScaleSeq Igneous Square Ramp Tunnel Arena.Pt Harp.Instrument

variable (z : Archive) [z.Ukulele] [z.Printer] [z.Lacquer]
variable (t : z.harp.Trade z.seed) (i : z.harp.Injector z.seed)
include t i

theorem seed_launch : z.harp.Launch z.seed :=
  launch_of_contracts t (z.liftOff i t) z.cooling z.mass_Z

theorem seed_warm : z.harp.WarmLaunch z.seed :=
  warmLaunch_of_contracts t (z.liftOff i t) z.cooling

theorem seed_engine [z.Weld] [z.PitchEngine] : z.harp.Engine z.seed where
  toLaunch := z.seed_launch t i
  pen0 := Fired.penalty_zero
  mutuality := fun _ _ => z.mutual_prox (z.mute_dense _) (z.mute_dense _)
  recycle := z.recyclable
  timed h u := (Fired.stageRow h u).recital.timed

end Archive
end OAI.NumberTheory.RankCircuits
