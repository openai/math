module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Lantern.Parallel
public import OAI.NumberTheory.RankCircuits.Harp.Unison
public import OAI.NumberTheory.RankCircuits.Harp.DrivePerm

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Archive
open NSA Igneous Harp Square Arena
variable (z : Archive) [z.Ukulele]

theorem sound_comm_parallel {r : Row} {i : Note z.E} (h : SingleRow r i)
    {p : HPerm (Actor z.E)} (m : Parallel r p) :
    Commute (z.permActor p) (z.sound (noteLine i)) := by
  unfold permActor sound Commute SemiconjBy
  have a := z.k.audition_pm p
  have b := (Vivid.note i).audition
  rw [← z.driveActor_mul a b, h.parallel m, z.driveActor_mul b a]

theorem note_transport (a b : Note z.E) (A) (h : NF.Audition A)
    (e : offset a = offset b)
    (s : A * play (noteLine a) = play (noteLine b) * A)
    (X : z.Z.Pt) :
    z.harp.note b (z.driveActor A X) = z.harp.note a X := by
  rw [z.harp_note_apply,z.harp_note_apply,e]
  unfold sound
  rw [← Obj.Iso.mul_apply, ← z.driveActor_mul (Vivid.note b).audition h,
    ← s, z.driveActor_mul h (Vivid.note a).audition, Obj.Iso.mul_apply]
  exact (z.driveActor A).owe ..

theorem range_zero {b} (a : Audible topS b) {s : Score z.E} {X : z.Z.Pt}
    (h : s.Range b (fun i => z.sound (noteLine i) X = X)) :
    z.harp.band a s X = 0 := by
  apply le_antisymm _ (Loss.nonneg ..)
  rw [← (z.harp.band a s).zero]
  apply (z.range_mute (S := {j | j X = X}) a h).pin
  intro i hi r
  rw [show i X = X from hi,i.embeds.zero, Pt.owe_self, Pt.owe_self]

end Archive
end OAI.NumberTheory.RankCircuits
