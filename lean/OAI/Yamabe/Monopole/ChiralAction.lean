module
public import OAI.Yamabe.Monopole.SpinGauge
public import OAI.Yamabe.Monopole.SpinorGauge
import OAI.Yamabe.Manifolds.BundleLinearEquiv
import Mathlib.GroupTheory.NoncommCoprod

namespace OAI

/-!
# Combined chiral representations

Tensor-like action on the coefficient space `Spinor`, combining quaternionic
spin action with gauge action. It descends through `SpinGaugeGroup` because each
central element in the kernel pair acts by minus one.
-/

public section
noncomputable section
namespace Yamabe.Monopole.SpinGaugeGroup
open Yamabe.Manifolds
open scoped InnerProductSpace Yamabe.NormedInstances

section
variable (p : Spin4 →G Sp1)

private theorem commute_spin_gauge (s : Sp1) (g : GaugeGroup) : Commute (Spinor.spin s)
    (Spinor.gauge g) := by
  refine DFunLike.ext _ _ fun v => ?_
  change Spinor.spin s (Spinor.gauge g v) = Spinor.gauge g (Spinor.spin s v)
  rw [Spinor.gauge_spin]

private def repUp : Spin4 × GaugeGroup →G (Spinor ≃L[ℝ] Spinor) :=
  let s := Spinor.spin.comp p
  ⟨s.toMonoidHom.noncommCoprod Spinor.gauge.toMonoidHom
     (fun x y => commute_spin_gauge (p x) y),
    show Smooth ⊤ (fun x : Spin4 × GaugeGroup => s x.1 * Spinor.gauge x.2) from
      (s.smooth.comp smooth_fst).gmul (Spinor.gauge.smooth.comp smooth_snd)⟩

private theorem rep_ker (hp : p (-1) = -1) : repUp p (-1, GaugeGroup.z) = 1 := by
  refine DFunLike.ext _ _ (fun v => ?_)
  change Spinor.spin (p (-1)) (Spinor.gauge GaugeGroup.z v) = v
  rw [hp, Spinor.spin_neg, Spinor.gauge_z, map_one]
  exact neg_neg _

end

/-- Positive chiral action. -/
def pos : SpinGaugeGroup →G (Spinor ≃L[ℝ] Spinor) :=
  lift (repUp (SmoothGroupHom.fst _ _)) (rep_ker (SmoothGroupHom.fst _ _) rfl)

theorem pos_proj (x : Spin4 × GaugeGroup) :
    pos (proj x) = Spinor.spin x.1.1 * Spinor.gauge x.2 := by
  exact lift_proj (repUp (SmoothGroupHom.fst _ _)) (rep_ker (SmoothGroupHom.fst _ _) rfl) x

theorem pos_proj_apply (x : Spin4 × GaugeGroup) (v : Spinor) :
    pos (proj x) v = Spinor.spin x.1.1 (Spinor.gauge x.2 v) :=
  DFunLike.congr_fun (pos_proj x) v

theorem pos_spin (s : Spin4) : pos (spin s) = Spinor.spin s.1 := by
  rw [← proj_inl, pos_proj]
  simp

theorem pos_gauge (g : GaugeGroup) : pos (gauge g) = Spinor.gauge g := by
  rw [← proj_inr, pos_proj]
  simp

theorem pos_of_rot_eq_one {k : SpinGaugeGroup} (h : rot k = 1) :
    pos k = Spinor.gauge (vert k) := by
  rw [← pos_gauge, gauge_vert_of_rot_eq_one h]

theorem norm_pos (k : SpinGaugeGroup) (v : Spinor) : ‖pos k v‖ = ‖v‖ := by
  obtain ⟨x, rfl⟩ := proj_surjective k
  rw [pos_proj_apply, Spinor.norm_spin, Spinor.norm_gauge]

theorem inner_pos (k : SpinGaugeGroup) (v w : Spinor) :
    ⟪pos k v, pos k w⟫_ℝ = ⟪v, w⟫_ℝ :=
  (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) (pos k)).mp (norm_pos k) v w

theorem tri_pos (k : SpinGaugeGroup) (v : Spinor) : Spinor.tri (pos k v) = pos k (Spinor.tri v) := by
  obtain ⟨x, rfl⟩ := proj_surjective k
  rw [pos_proj_apply, pos_proj_apply, ← Spinor.spin_tri, ← Spinor.gauge_tri]

theorem charged_pos (k : SpinGaugeGroup) (v : Spinor) :
    Spinor.charged (pos k v) = pos k (Spinor.charged v) := by
  obtain ⟨x, rfl⟩ := proj_surjective k
  rw [pos_proj_apply, pos_proj_apply, ← Spinor.spin_charged, ← Spinor.gauge_charged]

/-- Negative chiral action. -/
def neg : SpinGaugeGroup →G (Spinor ≃L[ℝ] Spinor) :=
  lift (repUp (SmoothGroupHom.snd _ _)) (rep_ker (SmoothGroupHom.snd _ _) rfl)

theorem neg_proj (x : Spin4 × GaugeGroup) :
    neg (proj x) = Spinor.spin x.1.2 * Spinor.gauge x.2 := by
  exact lift_proj (repUp (SmoothGroupHom.snd _ _)) (rep_ker (SmoothGroupHom.snd _ _) rfl) x

theorem neg_proj_apply (x : Spin4 × GaugeGroup) (v : Spinor) :
    neg (proj x) v = Spinor.spin x.1.2 (Spinor.gauge x.2 v) :=
  DFunLike.congr_fun (neg_proj x) v

theorem neg_spin (s : Spin4) : neg (spin s) = Spinor.spin s.2 := by
  rw [← proj_inl, neg_proj]
  simp

theorem neg_gauge (g : GaugeGroup) : neg (gauge g) = Spinor.gauge g := by
  rw [← proj_inr, neg_proj]
  simp

theorem neg_of_rot_eq_one {k : SpinGaugeGroup} (h : rot k = 1) :
    neg k = Spinor.gauge (vert k) := by
  rw [← neg_gauge, gauge_vert_of_rot_eq_one h]

theorem norm_neg (k : SpinGaugeGroup) (v : Spinor) : ‖neg k v‖ = ‖v‖ := by
  obtain ⟨x, rfl⟩ := proj_surjective k
  rw [neg_proj_apply, Spinor.norm_spin, Spinor.norm_gauge]

theorem inner_neg (k : SpinGaugeGroup) (v w : Spinor) :
    ⟪neg k v, neg k w⟫_ℝ = ⟪v, w⟫_ℝ :=
  (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) (neg k)).mp (norm_neg k) v w

theorem tri_neg (k : SpinGaugeGroup) (v : Spinor) : Spinor.tri (neg k v) = neg k (Spinor.tri v) := by
  obtain ⟨x, rfl⟩ := proj_surjective k
  rw [neg_proj_apply, neg_proj_apply, ← Spinor.spin_tri, ← Spinor.gauge_tri]

theorem charged_neg (k : SpinGaugeGroup) (v : Spinor) :
    Spinor.charged (neg k v) = neg k (Spinor.charged v) := by
  obtain ⟨x, rfl⟩ := proj_surjective k
  rw [neg_proj_apply, neg_proj_apply, ← Spinor.spin_charged, ← Spinor.gauge_charged]

end Yamabe.Monopole.SpinGaugeGroup

end

end

end OAI
