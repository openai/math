/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Archive.Clones
public import OAI.NumberTheory.RankCircuits.Archive.Lane

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Igneous NSA Growth ScaleSeq Square


namespace Igneous

variable (E : EC.Env)

abbrev ActorMat := (field E).mat (Actor E) (Actor E)
abbrev ActiveMat := (field E).mat (Active E) (Active E)

/-- Lift actor matrix to active lanes. -/
abbrev awaken : ActorMat E → ActiveMat E := (field E).strand _

theorem awaken_clone : NF.Clones (awaken E) :=
  (field E).clones_strand ..

end Igneous

set_option synthInstance.maxSize 4096
namespace Archive

variable (z : Archive)

/-- Lift an active matrix to the main station. -/
@[internal] def mainLift (A : ActiveMat z.E) : z.main.mat :=
  z.k.ditto z.Spect (z.k.strand (Pack z.E) A)

theorem mainLift_clone : NF.Clones z.mainLift :=
  (z.k.clones_ditto ..).comp (z.k.clones_strand ..)

example (A B : ActorMat z.E) :
    z.mainLift (awaken z.E (A+B)) =
      z.mainLift (awaken z.E A) + z.mainLift (awaken z.E B) := by
  rw [(awaken_clone z.E).add, z.mainLift_clone.add]

end Archive
end OAI.NumberTheory.RankCircuits
