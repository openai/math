module
public import OAI.Yamabe.Clutching.RadialProjection
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.LinearAlgebra.PositiveDeterminant
import Mathlib.LinearAlgebra.Transvection.Basic

namespace OAI

noncomputable section

namespace Yamabe.Clutching.Hopf
open Quaternion ContinuousMap
open scoped Quaternion unitInterval

@[expose] public def HomotopicToPower (f : S → ℍ) : Prop :=
  ∃ n : ℤ, RadiallyHomotopic f (ContinuousMap.id S ^ n)

namespace HomotopicToPower

public theorem const {q : ℍ} (hq : q ≠ 0) : HomotopicToPower (fun _ => q) :=
  ⟨0, by rw [zpow_zero]; exact RadiallyHomotopic.const hq⟩

public theorem mul {f g : S → ℍ} (hf : HomotopicToPower f) (hg : HomotopicToPower g) :
    HomotopicToPower (fun x => f x * g x) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  exact ⟨m+n, by rw [zpow_add]; exact hm.mul hn⟩

public theorem deform {f a : S → ℍ} (ha : HomotopicToPower a) (F : I × S → ℍ) (c : Continuous F)
    (h0 : ∀ x, F (0, x) = f x) (h1 : ∀ x, F (1, x) = a x)
    (nz : ∀ p, F p ≠ 0) : HomotopicToPower f := by
  obtain ⟨n, hn⟩ := ha
  exact ⟨n, hn.deform F c h0 h1 nz⟩

private def realPart : ℍ →ₗ[ℝ] ℝ where
  toFun x := x.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def R : ℍ →L[ℝ] ℍ :=
  (LinearMap.transvection realPart (-2)).toContinuousLinearMap

private theorem R_apply (x) : R x = -star x := by
  change x + x.re • (-2) = _
  rw [show (2 : ℍ) = 1 + 1 by exact one_add_one_eq_two.symm]
  ext <;> simp

private theorem det_R : R.det = -1 := by
  rw [show R.det = 1 + realPart (-2) from LinearMap.transvection.det _ _]
  change 1 + (-2 : ℍ).re = _
  rw [show (2 : ℍ) = 1 + 1 by exact one_add_one_eq_two.symm]
  simp

private theorem pow_R : HomotopicToPower (fun x => R x) := by
  let j := ContinuousMap.id S
  have : (fun x : S => R x) = fun x => -1 * ((j⁻¹) x : ℍ) := by
    funext x
    change R x = -1 * (x : ℍ)⁻¹
    rw [R_apply, neg_one_mul, Quaternion.inv_def, normSq_eq_norm_mul_self,
      norm_S, one_mul, inv_one, one_smul]
  rw [this]
  apply (const (neg_ne_zero.mpr one_ne_zero)).mul
  exact ⟨-1, by rw [zpow_neg, zpow_one]; exact RadiallyHomotopic.refl _⟩

private theorem nz_map {A : ℍ →L[ℝ] ℍ} (ha : A.det ≠ 0) {x : ℍ} (hx : x ≠ 0) :
    A x ≠ 0 := (map_ne_zero_iff _ (A.toLinearMap.equivOfDetNeZero ha).injective).mpr hx

private theorem post_pos {f : S → ℍ} (hf : HomotopicToPower f) (cf : Continuous f) (nf : ∀ x, f x ≠ 0)
    {A : ℍ →L[ℝ] ℍ} (ha : 0 < A.det) : HomotopicToPower (fun x => A (f x)) := by
  obtain ⟨p, hp⟩ := LinearAlgebra.PositiveDeterminant.joinedIn_one ha
  refine hf.deform (fun z => p z.1 (f z.2))
    ((p.continuous.comp continuous_fst).clm_apply (cf.comp continuous_snd)) ?_ ?_ ?_
  · intro x; exact congrArg (· (f x)) p.source
  · intro x; exact congrArg (· (f x)) p.target
  · intro z
    exact nz_map (ne_of_gt (hp z.1)) (nf z.2)

private theorem linear {A : ℍ →L[ℝ] ℍ} (ha : A.det ≠ 0) :
    HomotopicToPower (fun x => A x) := by
  rcases lt_or_gt_of_ne ha with h | h
  · have h' : 0 < (A * R).det := by
      rw [show (A * R).det = A.det * R.det from
        LinearMap.det_comp A.toLinearMap R.toLinearMap, det_R, mul_neg_one]
      exact neg_pos.mpr h
    have eq : (fun x : S => A x) = fun x : S => (A * R) (R x) := by
      funext x
      change A x = A (R (R x))
      rw [R_apply, R_apply, star_neg, star_star, neg_neg]
    rw [eq]
    exact pow_R.post_pos (R.continuous.comp continuous_subtype_val)
      (fun x => nz_map (by rw [det_R]; norm_num) (nz_S x)) h'
  · have : HomotopicToPower (fun x => x) := ⟨1, by rw [zpow_one]; exact RadiallyHomotopic.refl (ContinuousMap.id S)⟩
    exact this.post_pos continuous_subtype_val nz_S h

public theorem affine {A : ℍ →L[ℝ] ℍ} (ha : Function.Injective A)
    {p : ℍ} (hp : ‖p‖ < 1) : HomotopicToPower (fun x => A (x - p)) := by
  have hd : A.det ≠ 0 := by
    change LinearMap.det A.toLinearMap ≠ 0
    rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_ker_eq_bot,
      LinearMap.ker_eq_bot]
    exact ha
  refine (linear hd).deform (fun z => A (z.2 - (1 - (z.1 : ℝ)) • p))
    (by fun_prop) (by simp) (by simp) ?_
  rintro ⟨t,x⟩
  apply nz_map hd
  rw [sub_ne_zero]
  change (x : ℍ) ≠ (1 - (t : ℝ)) • p
  intro he
  have hx := norm_S x
  rw [he, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)] at hx
  nlinarith [norm_nonneg p, t.2.1]

end HomotopicToPower
end Yamabe.Clutching.Hopf

end

end OAI
