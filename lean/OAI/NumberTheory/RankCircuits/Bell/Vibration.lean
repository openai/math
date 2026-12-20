module
-- OAI.NumberTheory.EllipticRank: sparse seam.
public import OAI.NumberTheory.RankCircuits.Lantern.Seed
public import OAI.NumberTheory.RankCircuits.Bell.Play
public import OAI.NumberTheory.RankCircuits.Carillon.Unison

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Archive
open NSA Growth ScaleSeq Igneous Square Ramp Tunnel Arena.Pt

open Sync

/-- Starting geometry supplied by the printer construction. -/
def Forte (z : Archive) [z.Ukulele] [z.Printer] : Prop :=
  ∃ f : Profile, Profiled z.motionPlay z.seed f

end Archive
end OAI.NumberTheory.RankCircuits
