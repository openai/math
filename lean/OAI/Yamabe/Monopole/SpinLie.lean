module

public import OAI.Yamabe.Monopole.SpinSmooth
public import OAI.Yamabe.Manifolds.Lie.Product

namespace OAI

/-! The Lie algebra of SO(4), modeled definitionally on that of Spin(4). -/

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.Monopole
open Manifolds Filter Topology

namespace SO4

open Spin4 in
@[reducible] instance : LieGroup SO4 := LieGroup.of {
  toSmoothGroup := inferInstance
  toUnparameterized := inferInstance
  Lie := Lie Spin4
  exp := fun x => rot (Lie.exp Spin4 x)
  log := fun R => Lie.log Spin4 (pick R)
  smooth_exp := rot.smooth.comp (Lie.smooth_exp _)
  smoothAt_log := (Lie.smoothAt_log _).comp_of_eq sa_pick pick_one
  log_exp_eventually := by
    have h : Tendsto (Lie.exp Spin4) (𝓝 0) (𝓝 1) :=
      le_of_eq (Lie.map_exp_nhds Spin4)
    filter_upwards [Lie.log_exp_ee Spin4, h.eventually eventually_pick_rot] with x hx hy
    rw [hy, hx]
  exp_log_eventually := by
    have h : Tendsto pick (𝓝 1) (𝓝 1) := by simpa using sa_pick.continuousAt.tendsto
    filter_upwards [h.eventually (Lie.exp_log_ee Spin4)] with R hR
    rw [hR, rot_pick]
  exp_add_smul := by intros; rw [Lie.exp_add_smul, map_mul]
}

lemma exp_def (x : Lie SO4) :
    Lie.exp SO4 x = Spin4.rot (Lie.exp Spin4 x) := rfl

lemma log_def (R : SO4) :
    Lie.log SO4 R = Lie.log Spin4 (Spin4.pick R) := rfl

/-- Positive component of an infinitesimal rotation. -/
def posProj : Lie SO4 →L[ℝ] ImaginaryQuaternion := .fst ℝ _ _

def negProj : Lie SO4 →L[ℝ] ImaginaryQuaternion := .snd ℝ _ _

@[simp] lemma posProj_apply (x : Lie SO4) : posProj x = x.1 := rfl
@[simp] lemma negProj_apply (x : Lie SO4) : negProj x = x.2 := rfl

end SO4

namespace Spin4

theorem dLie_rot : rot.dLie = (ContinuousLinearMap.id ℝ (Lie Spin4)) :=
  rot.dLie_unique _ (fun _ => rfl)

@[simp] theorem dLie_rot_apply (x : Lie Spin4) : rot.dLie x = x := by
  rw [dLie_rot]; rfl

variable {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
variable (f : Spin4 →G H) (hf : f (-1) = 1)

theorem dLie_lift : (lift f hf).dLie = f.dLie := by
  apply SmoothGroupHom.dLie_unique
  intro x
  rw [SO4.exp_def, lift_rot, f.map_exp]

@[simp] theorem dLie_lift_apply (x : Lie SO4) : (lift f hf).dLie x = f.dLie x := by
  rw [dLie_lift]

end Spin4
end Yamabe.Monopole

end

end OAI
