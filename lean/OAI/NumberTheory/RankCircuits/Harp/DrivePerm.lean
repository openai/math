/- Changed for OAI.NumberTheory.EllipticRank: Ukulele. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Drive

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous
set_option synthInstance.maxSize 4096

variable (z : Archive) [z.Ukulele]

def permAux (f : HPerm (Active z.E)) : z.Z.Aut := z.driveAux (z.k.pm f)

@[legal] theorem legal_permAux : Legal z.permAux := by unfold permAux; legal

@[simp] theorem permAux_one : z.permAux 1 = 1 := by
  rw [permAux,NF.pm_one,driveAux_one]

theorem permAux_mul (f g) : z.permAux (f*g) = z.permAux f * z.permAux g := by
  rw [permAux,NF.pm_mul]
  exact z.driveAux_mul (NF.audition_pm ..) (NF.audition_pm ..)

theorem permAux_inv (f) : z.permAux f⁻¹ = (z.permAux f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← permAux_mul,inv_mul_cancel,permAux_one])

def permActor (f : HPerm (Actor z.E)) : z.Z.Aut := z.driveActor (z.k.pm f)

@[legal] theorem legal_permActor : Legal z.permActor := by unfold permActor; legal

@[simp] theorem permActor_one : z.permActor 1 = 1 := by
  rw [permActor,NF.pm_one,driveActor_one]

theorem permActor_mul (f g) : z.permActor (f*g) = z.permActor f * z.permActor g := by
  rw [permActor,NF.pm_mul]
  exact z.driveActor_mul (NF.audition_pm ..) (NF.audition_pm ..)

theorem permActor_inv (f) : z.permActor f⁻¹ = (z.permActor f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← permActor_mul,inv_mul_cancel,permActor_one])

theorem permActor_eq (f) : z.permActor f = z.permAux (pprod f 1) :=
  congrArg z.driveAux (z.k.strand_pm _ f)

/-- Motion by marker-group action on Sharp. -/
def motion (s : Move) := z.permActor (moveActor z.E s)

@[legal] theorem legal_motion : Legal z.motion := by unfold motion; legal

@[simp] theorem motion_one : z.motion 1 = 1 := by simp [motion,moveActor_one]

theorem motion_mul (s t) : z.motion (s*t) = z.motion s * z.motion t := by
  simp [motion,moveActor_mul,permActor_mul]

theorem motion_inv (s) : z.motion s⁻¹ = (z.motion s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← motion_mul,inv_mul_cancel,motion_one])

end OAI.NumberTheory.RankCircuits.Archive
