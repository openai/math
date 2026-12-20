module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Lantern.Seed
public import OAI.NumberTheory.RankCircuits.Mac.Ignition
public import OAI.NumberTheory.RankCircuits.Harp.Sound

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Archive
open NSA Growth ScaleSeq Igneous Square Ramp Tunnel Arena.Pt
open scoped Rack
set_option linter.unusedSectionVars false

variable (z : Archive) [z.Ukulele] [z.Printer]
variable {B C : Obj.{0}}
open Hearth

/-- Reachable by permitted activation programs from the seed. -/
abbrev Node (p : Permit) := z.harp.Trail p z.seed

abbrev Fired (p : Permit) := z.harp.Fired p z.seed
abbrev Charged (p : Permit) := z.harp.Charged p z.seed

abbrev spark := z.harp.spark

theorem node_seed (p : Permit) : z.Node p z.seed :=
  Harp.Instrument.Trail.self ..

theorem Node.visored {z : Archive} [z.Ukulele] [z.Printer] {p : Permit} {X : z.Z.Pt} (h : z.Node p X) :
    X.box (visor + visor) :=
  h.box z.box_seed

example : visor + visor ≤ topS.res seedCap := by rtrop

example : Legal z.spark := by legal

end Archive
end OAI.NumberTheory.RankCircuits
