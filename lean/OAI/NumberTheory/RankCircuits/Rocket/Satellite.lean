module
-- OAI.NumberTheory.EllipticRank: sparse printer, upper interface only.
public import OAI.NumberTheory.RankCircuits.Lantern.Seed
public import OAI.NumberTheory.RankCircuits.Archive.Lift
public import OAI.NumberTheory.RankCircuits.Flags.ViewLeak
public import OAI.NumberTheory.RankCircuits.Harp.Sample
public import OAI.NumberTheory.RankCircuits.Hearth.Score
public import OAI.NumberTheory.RankCircuits.Leaf.NormalResidue
public import OAI.NumberTheory.RankCircuits.Mac.Swing
public import OAI.NumberTheory.RankCircuits.Mac.Base

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Printer]

open Hearth Tunnel Ramp Harp

/-- Arch trial hypothesis for a printer. `gala` can differ
from the default drop; it has to agree there on `z.seed` and give
the required leakage identities on the satellite (while movement
bounds before dropping can already use `topS`). -/
class Lacquer where
  satellite : Fuel → z.Z.Pt
  gala : z.Z.Drop z.High
  stats_seed : z.seed.Fits gS ∧ gala z.seed = z.Zdrop z.seed
  satFits (f) : (satellite f).Fits gS
  sat_leak {f : Fuel} (ok : f.OK) :
    (f.mock z.E).Uses (fun i =>
      (gala (satellite f)).leak
        (z.main.ver hiSlot (z.mainLift (noteMat i))) (gala (satellite f)) = 0)
  sat_cost {f : Fuel} (ok : f.OK) :
    (satellite f).d z.seed ^ 2 ≤ topS.res (f.debit z.E + U^1600)

  sat_d {f g : Fuel} (sg : f.Swing g) :
    (satellite f).d (satellite g) ≤
      topS.res (f.sigma g) + topS.res (f.sigma g/U^60 + U^530)
  sat_tail {f g : Fuel} (sg : f.Swing g) (t) :
    (satellite f).tail (satellite g) t ≤
      Normal.rtail (topS.res (f.sigma g)) t + topS.res (f.sigma g/U^60 + U^530)

export Lacquer (satellite gala stats_seed satFits sat_leak sat_cost sat_d sat_tail)

example [z.Lacquer] (f) : (z.satellite f).Fits gS := z.satFits f

end OAI.NumberTheory.RankCircuits.Archive
