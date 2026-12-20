/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.DrivePerm
public import OAI.NumberTheory.RankCircuits.Harp.Sound
public import OAI.NumberTheory.RankCircuits.Harp.Reprise

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous
set_option synthInstance.maxSize 4096

namespace Harp

variable {E : EC.Env} {u : Line E}

theorem Soft.reprise (a : Soft u) (s : Move) : Soft (reprise s u) :=
  fun _ => by rw [reprise_apply]; exact a _

theorem Vivid.reprise (a : Vivid u) (s : Move) : Vivid (reprise s u) :=
  ⟨a.soft.reprise _,a.ring.reprise _⟩

end Harp

namespace Archive

open Harp Arena

variable (z : Archive) [z.Ukulele]

theorem sound_hum (x : Stroke z.E) :
    z.sound (hum x) = z.permActor (actorShift x) := by
  rw [sound,play_hum,permActor]

theorem sound_motion {u} (a : Vivid u) (s : Move) :
    z.sound u * z.motion s = z.motion s * z.sound (reprise s u) := by
  rw [sound,sound,motion,permActor,← z.driveActor_mul a.audition (NF.audition_pm ..),
    ← z.driveActor_mul (NF.audition_pm ..) (a.reprise s).audition,play_reprise]

theorem sound_motion_apply {u} (a : Vivid u) (s : Move) (X) :
    z.sound u (z.motion s X) = z.motion s (z.sound (reprise s u) X) :=
  congrArg (fun i : z.Z.Aut => i X) (z.sound_motion a s)

theorem owe_motion {u} (a : Vivid u) (s : Move) (X Y k) :
    (z.sound u (z.motion s X)).owe (z.motion s Y) k =
      (z.sound (reprise s u) X).owe Y k := by
  rw [z.sound_motion_apply a,(z.motion s).owe]

end Archive
end OAI.NumberTheory.RankCircuits
