module

public import OAI.Yamabe.Monopole.SpinCore
public import OAI.Yamabe.Monopole.QuaternionGroup
public import OAI.Yamabe.Manifolds.BundleLinearEquivCharts
import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace OAI

/-! Smooth structures; the spin covering. -/

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.Monopole
open Manifolds Filter Topology
open scoped Quaternion ContDiff

variable {n : ℕ∞}

local notation "Mat" => E4 →L[ℝ] E4

namespace SO4

instance : Space SO4 := Space.induced mat continuous_mat
instance : Unparameterized SO4 := ⟨fun _ _ => rfl⟩

section
variable {X : Type*} [TopologicalSpace X] [Space X]
    {f : X → SO4} {s : Set X} {x : X}

lemma sw_iff : SmoothWithin n f s x ↔ SmoothWithin n (fun y => mat (f y)) s x :=
  smoothWithin_induced_iff isEmbedding_mat.isInducing

lemma sa_iff : SmoothAt n f x ↔ SmoothAt n (fun y => mat (f y)) x :=
  sw_iff

lemma smooth_iff : Smooth n f ↔ Smooth n (fun y => mat (f y)) :=
  smooth_induced_iff isEmbedding_mat.isInducing

lemma so_iff : SmoothOn n f s ↔ SmoothOn n (fun y => mat (f y)) s :=
  smoothOn_induced_iff isEmbedding_mat.isInducing
end

lemma smooth_mat : Smooth ⊤ mat := smooth_induced continuous_mat

instance : SmoothGroup SO4 where
  smooth_mul := by
    apply smooth_iff.mpr
    simp only [map_mul]
    have h : Smooth ⊤ (fun p : (Mat) × (Mat) => p.1 * p.2) :=
      Smooth.of_contDiff (contDiff_fst.mul contDiff_snd)
    exact h.comp ((smooth_mat.comp smooth_fst).prodMk (smooth_mat.comp smooth_snd))
  smooth_inv := by
    let adj : (Mat) ≃ₗᵢ[ℝ] (Mat) := ContinuousLinearMap.adjoint
    apply smooth_iff.mpr
    have he (R : SO4) : mat R⁻¹ = adj (mat R) := (val R).adjoint_eq_symm.symm
    simp only [he]
    exact (Smooth.of_contDiff adj.toContinuousLinearEquiv.contDiff).comp smooth_mat

def gl : SO4 →G (E4 ≃L[ℝ] E4) where
  toFun R := (val R).toContinuousLinearEquiv
  map_one' := rfl
  map_mul' _ _ := rfl
  smooth' := by
    exact (smooth_induced_iff isEmbedding_clePair.isInducing).mpr
      (smooth_mat.prodMk (smooth_mat.comp SmoothGroup.smooth_inv))

@[simp] lemma gl_apply (R : SO4) (x : E4) : gl R x = val R x := rfl
@[simp] lemma gl_clm (R : SO4) : (gl R).toContinuousLinearMap = mat R := rfl
lemma gl_def (R : SO4) : gl R = (val R).toContinuousLinearEquiv := rfl

end SO4

namespace Spin4
open Yamabe.E4 (quat)

private def rotExt (q : ℍ × ℍ) : Mat :=
  LinearMap.toContinuousLinearMap {
    toFun x := quat.symm (q.2 * quat x * Sp1.qstar q.1)
    map_add' := by intros; simp [mul_add, add_mul]
    map_smul' := by intros; simp
  }

private lemma rotExt_apply (q : ℍ × ℍ) (x : E4) :
    rotExt q x = quat.symm (q.2 * quat x * Sp1.qstar q.1) := rfl

private lemma rotExt_smooth : Smooth ⊤ rotExt := by
  apply Smooth.of_contDiff
  rw [contDiff_clm_apply_iff]
  intro x
  simp only [rotExt_apply]
  exact quat.symm.toContinuousLinearEquiv.contDiff.comp
    ((contDiff_snd.mul contDiff_const).mul (Sp1.qstar.contDiff.comp contDiff_fst))

lemma smooth_coverHom : Smooth ⊤ coverHom := by
  apply SO4.smooth_iff.mpr
  have he (s : Spin4) : SO4.mat (coverHom s) = rotExt (s.1, s.2) := by
    ext x : 1
    apply quat.injective
    rw [SO4.mat_apply, quat_coverHom, rotExt_apply, quat.apply_symm_apply]; rfl
  simp only [he]
  have h : Smooth ⊤ (fun s : Spin4 => ((s.1 : ℍ), (s.2 : ℍ))) :=
    (Sp1.smooth_coe.comp smooth_fst).prodMk (Sp1.smooth_coe.comp smooth_snd)
  exact rotExt_smooth.comp h

def rot : Spin4 →G SO4 := ⟨coverHom, smooth_coverHom⟩

theorem surjective_rot : Function.Surjective rot := surjective_coverHom

lemma quat_rot (s : Spin4) (x : E4) :
    quat (SO4.val (rot s) x) = s.2 * quat x * star (s.1 : ℍ) :=
  quat_coverHom s x

lemma rot_eq_one (s : Spin4) : rot s = 1 ↔ s = 1 ∨ s = -1 := coverHom_eq_one s

lemma rot_eq (s t : Spin4) : rot s = rot t ↔ s = t ∨ s = -t := coverHom_eq s t

@[simp] lemma rot_neg (s : Spin4) : rot (-s) = rot s := coverHom_neg s

@[simp] lemma rot_pick (R : SO4) : rot (pick R) = R := coverHom_pick R

private lemma sa_fst :
    SmoothAt ⊤ (fun R => ((pick R).1 : ℍ)) 1 := by
  have h : Smooth ⊤ (fun R => extract (SO4.mat R)) :=
    (Smooth.of_contDiff extract.contDiff).comp SO4.smooth_mat
  have hn : SmoothAt ⊤ (fun x : ℍ => ‖x‖⁻¹ • x) 1 := by
    apply SmoothAt.of_eventually_contDiffAt
    filter_upwards [eventually_ne_nhds one_ne_zero] with x hx
    exact ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  rw [← show extract (SO4.mat 1) = 1 by simp] at hn
  refine (hn.comp (f:=fun R => extract (SO4.mat R)) (h 1)).congr_of_eventuallyEq ?_
  filter_upwards [h.continuous.continuousAt.eventually_ne (x:=1) (y:=0) (by simp)] with R hR
  exact fst_eq (coverHom_pick R) (pick_nonneg R) hR

private lemma smooth_col :
    Smooth ⊤ (fun R => quat (SO4.mat R (quat.symm 1))) := by
  have h : Smooth ⊤ (fun A : Mat => quat (A (quat.symm 1))) := by
    apply Smooth.of_contDiff
    have hv : ContDiff ℝ ∞ (fun A : Mat => A (quat.symm 1)) :=
      contDiff_id.clm_apply contDiff_const
    exact quat.toContinuousLinearEquiv.contDiff.comp hv
  exact h.comp SO4.smooth_mat

private lemma sa_snd :
    SmoothAt ⊤ (fun R => ((pick R).2 : ℍ)) 1 := by
  have he (R : SO4) := snd_eq (coverHom_pick R)
  simp only [he]
  have h : Smooth ⊤ (fun p : ℍ × ℍ => p.1 * p.2) :=
    Smooth.of_contDiff (contDiff_fst.mul contDiff_snd)
  exact h.comp_smoothAt ((smooth_col 1).prodMk sa_fst)

lemma sa_pick : SmoothAt ⊤ pick 1 := by
  change SmoothAt ⊤ (fun R => ((pick R).1, (pick R).2)) 1
  apply SmoothAt.prodMk <;> apply (smoothAt_induced_iff Sp1.isometry_coe.isEmbedding.isInducing).mpr
  · exact sa_fst
  · exact sa_snd

lemma eventually_pick_rot : ∀ᶠ s in 𝓝 (1 : Spin4), pick (rot s) = s := by
  have hc : Continuous (fun s : Spin4 => (s.2 : ℍ).re) :=
    Quaternion.continuous_re.comp (Sp1.continuous_coe.comp continuous_snd)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (a:=0) (by simp))] with s hs
  rcases (rot_eq ..).mp (rot_pick (rot s)) with h|h
  · exact h
  · have := pick_nonneg (rot s)
    rw [h] at this
    simp at this
    exact (not_lt_of_ge this hs).elim

def liftAt (s : Spin4) (R : SO4) : Spin4 := s * pick ((rot s)⁻¹ * R)

@[simp] lemma rot_liftAt (s : Spin4) (R : SO4) : rot (liftAt s R) = R := by
  simp [liftAt]

@[simp] lemma liftAt_self (s : Spin4) : liftAt s (rot s) = s := by simp [liftAt]

lemma sa_liftAt (s : Spin4) : SmoothAt ⊤ (liftAt s) (rot s) :=
  smoothAt_const.gmul (sa_pick.comp_of_eq
    (show SmoothAt ⊤ (fun R => (rot s)⁻¹ * R) (rot s) from smoothAt_const.gmul smoothAt_id) (by simp))

lemma eventually_liftAt_rot (s : Spin4) : ∀ᶠ t in 𝓝 s, liftAt s (rot t) = t := by
  have h : Tendsto (fun t => s⁻¹ * t) (𝓝 s) (𝓝 1) := by
    simpa using! ((continuous_const (y:=s⁻¹)).mul continuous_id').tendsto s
  filter_upwards [h.eventually eventually_pick_rot] with t ht
  simpa [liftAt] using congrArg (s * ·) ht

lemma smooth_of_rot {Y : Type*} [TopologicalSpace Y] [Space Y] {f : SO4 → Y}
    (h : Smooth ⊤ (fun s => f (rot s))) : Smooth ⊤ f := by
  intro R
  obtain ⟨s,rfl⟩ := surjective_rot R
  simpa [Function.comp_def] using h.comp_smoothAt (sa_liftAt s)

variable {H : Type*} [Group H] [TopologicalSpace H] [Space H]
variable (f : Spin4 →G H) (hf : f (-1) = 1)

include hf in
lemma f_pick_rot (s : Spin4) : f (pick (rot s)) = f s := by
  rcases (rot_eq ..).mp (rot_pick (rot s)) with h|h
  · rw [h]
  · rw [h, ← neg_one_mul', map_mul, hf, one_mul]

/-- Descend a smooth homomorphism killing `-1`. -/
def lift (hf : f (-1) = 1) : SO4 →G H where
  toFun R := f (pick R)
  map_one' := by simp
  map_mul' := by
    intro R S
    obtain ⟨s,rfl⟩ := surjective_rot R
    obtain ⟨t,rfl⟩ := surjective_rot S
    rw [← map_mul, f_pick_rot f hf, f_pick_rot f hf, f_pick_rot f hf, map_mul]
  smooth' := by apply smooth_of_rot; simpa only [f_pick_rot f hf] using f.smooth

@[simp] lemma lift_rot (s : Spin4) : lift f hf (rot s) = f s := f_pick_rot f hf s

end Spin4
end Yamabe.Monopole

end

end OAI
