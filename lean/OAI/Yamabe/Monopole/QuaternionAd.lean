module

public import OAI.Yamabe.Monopole.QuaternionBasic

namespace OAI

/-!
# Adjoint action of unit quaternions
-/

@[expose] public noncomputable section

namespace Yamabe.Monopole

open scoped Quaternion
open Function

namespace Sp1

variable (g h : Sp1) (q : ℍ) (v : ImaginaryQuaternion)

theorem re_mul_comm (q r : ℍ) : (q*r).re = (r*q).re := by simp [mul_comm]

@[simp] theorem mul_star : (g : ℍ) * star (g : ℍ) = 1 := by simp [Quaternion.self_mul_star]

@[simp] theorem star_mul_self : star (g : ℍ) * (g : ℍ) = 1 := by simp [Quaternion.star_mul_self]

@[simp] theorem re_conjugate : ((g : ℍ) * q * star (g : ℍ)).re = q.re := by
  rw [re_mul_comm, ← mul_assoc, star_mul_self, one_mul]

def adL (g : Sp1) : ImaginaryQuaternion →ₗ[ℝ] ImaginaryQuaternion where
  toFun v := ImaginaryQuaternion.im ((g : ℍ) * ImaginaryQuaternion.quat v * star (g : ℍ))
  map_add' := by intros; simp [mul_add, add_mul]
  map_smul' := by intros; simp

theorem quat_adL :
    ImaginaryQuaternion.quat (adL g v) = (g : ℍ) * ImaginaryQuaternion.quat v * star (g : ℍ) := by
  change ImaginaryQuaternion.quat (ImaginaryQuaternion.im _) = _
  rw [ImaginaryQuaternion.quat_im]
  generalize hx : (g : ℍ) * ImaginaryQuaternion.quat v * star (g : ℍ) = x
  have : x.re = 0 := by rw [← hx, re_conjugate, ImaginaryQuaternion.quat_re]
  ext <;> simp [this]

theorem adL_one : adL 1 v = v := by
  apply ImaginaryQuaternion.quat_injective; simp [quat_adL]

theorem adL_mul : adL (g*h) v = adL g (adL h v) := by
  apply ImaginaryQuaternion.quat_injective; simp [quat_adL, mul_assoc]

/-- Adjoint action by quaternion conjugation on imaginary quaternions. -/
def ad : Sp1 →* (ImaginaryQuaternion ≃ₗᵢ[ℝ] ImaginaryQuaternion) where
  toFun g := {
    __ := adL g
    norm_map' := by
      intro v
      change ‖adL g v‖ = _
      rw [← ImaginaryQuaternion.norm_quat, quat_adL]
      simp
    invFun := adL g⁻¹
    left_inv := by intro v; change adL _ (adL _ v) = v; rw [← adL_mul, inv_mul_cancel, adL_one]
    right_inv := by intro v; change adL _ (adL _ v) = v; rw [← adL_mul, mul_inv_cancel, adL_one]
  }
  map_one' := by ext v : 1; exact adL_one v
  map_mul' := by intros; ext v : 1; exact adL_mul _ _ _

theorem quat_ad :
    ImaginaryQuaternion.quat (ad g v) = (g : ℍ) * ImaginaryQuaternion.quat v * star (g : ℍ) := quat_adL ..

theorem ad_apply :
    ad g v = ImaginaryQuaternion.im ((g : ℍ) * ImaginaryQuaternion.quat v * star (g : ℍ)) := rfl

@[fun_prop]
theorem continuous_ad {X : Type*} [TopologicalSpace X] {g : X → Sp1} {v : X → ImaginaryQuaternion}
    (hg : Continuous g) (hv : Continuous v) : Continuous (fun x => ad (g x) (v x)) := by
  simp_rw [ad_apply]
  fun_prop

theorem ad_eq_iff (w : ImaginaryQuaternion) :
    ad g v = w ↔ (g : ℍ) * ImaginaryQuaternion.quat v = ImaginaryQuaternion.quat w * (g : ℍ) := by
  rw [← ImaginaryQuaternion.quat_injective.eq_iff, quat_ad]
  constructor
  · intro h; rw [← h, mul_assoc _ (star _), star_mul_self, mul_one]
  · intro h; rw [h, mul_assoc, mul_star, mul_one]

/-- Normalize a nonzero quaternion to a unit quaternion. -/
def normalize (q : ℍ) : Sp1 := by
  classical
  exact if h : q ≠ 0 then mk (‖q‖⁻¹ • q) (by simp [norm_smul, h]) else 1

theorem coe_normalize {q : ℍ} (h : q ≠ 0) :
    (normalize q : ℍ) = ‖q‖⁻¹ • q := by
  unfold normalize; rw [dite_eq_left h]; rfl

theorem continuousAt_normalize {q : ℍ} (h : q ≠ 0) : ContinuousAt normalize q := by
  refine isometry_coe.isEmbedding.continuousAt_iff.mpr ?_
  have : ContinuousAt (fun q : ℍ => ‖q‖⁻¹ • q) q := by fun_prop (disch := simpa)
  refine this.congr ?_
  filter_upwards [eventually_ne_nhds h] with z hz using (coe_normalize hz).symm

theorem quat_self_mul {v : ImaginaryQuaternion} (hv : ‖v‖ = 1) :
    ImaginaryQuaternion.quat v * ImaginaryQuaternion.quat v = -1 := by
  have := Quaternion.self_mul_star (ImaginaryQuaternion.quat v)
  rw [Quaternion.normSq_eq_norm_mul_self, ImaginaryQuaternion.norm_quat, hv] at this
  simpa using congrArg Neg.neg this

open ImaginaryQuaternion

/-- Local section taking axis Z to a given unit vector, continuous except at -Z.
Normalization chosen to give identity at Z. -/
def versor (v : ImaginaryQuaternion) : Sp1 := normalize (quat v + quat Z) * i⁻¹

theorem add_Z_ne {v : ImaginaryQuaternion} (hv : v ≠ -Z) : quat v + quat Z ≠ 0 :=
  fun h => hv (quat_injective (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h))

theorem continuousAt_versor {v : ImaginaryQuaternion} (hv : v ≠ -Z) : ContinuousAt versor v :=
  ((continuousAt_normalize (add_Z_ne hv)).comp (f := fun v => quat v + quat Z) (quat.continuous.continuousAt.add_const _)).mul
    continuousAt_const

theorem ad_mul : ad (g*h) v = ad g (ad h v) := adL_mul ..

theorem ad_versor_Z {v : ImaginaryQuaternion} (hn : ‖v‖ = 1) (hv : v ≠ -Z) : ad (versor v) Z = v := by
  have hm : ad i⁻¹ Z = Z := by
    rw [ad_eq_iff]
    simp
  rw [versor, ad_mul, hm, ad_eq_iff, coe_normalize (add_Z_ne hv),
    mul_smul_comm, smul_mul_assoc, mul_add, add_mul, quat_self_mul hn,
    quat_self_mul (v := Z) (by simp [Z]), add_comm (-1) (quat v * quat Z)]

@[simp] theorem versor_Z : versor Z = 1 := by
  rw [versor, mul_inv_eq_one, ← two_smul ℝ (quat Z)]
  apply ext
  have n : ‖(2:ℝ) • quat Z‖ = 2 := by simp only [norm_smul, norm_quat, Z]; norm_num
  have h : (2:ℝ) • quat Z ≠ 0 := by rw [← norm_ne_zero_iff, n]; norm_num
  rw [coe_normalize h, n, inv_smul_smul₀ (by norm_num : (2:ℝ)≠0), coe_i]

theorem ad_j_Z : ad j Z = -Z := by
  rw [ad_eq_iff]
  ext <;> simp [Y,Z]

theorem exists_ad_Z {v : ImaginaryQuaternion} (hn : ‖v‖ = 1) : ∃ g, ad g Z = v := by
  by_cases hv : v = -Z
  · rw [hv]; exact ⟨j, ad_j_Z⟩
  · exact ⟨_, ad_versor_Z hn hv⟩

/-- The fixed vectors for the adjoint action. -/
def fixed (g : Sp1) : Submodule ℝ ImaginaryQuaternion :=
  LinearMap.ker ((ad g).toLinearEquiv.toLinearMap - LinearMap.id)

@[simp] theorem mem_fixed : v ∈ fixed g ↔ ad g v = v := sub_eq_zero

theorem mem_fixed_comm : v ∈ fixed g ↔
    quat (ImaginaryQuaternion.im (g : ℍ)) * quat v = quat v * quat (ImaginaryQuaternion.im (g : ℍ)) := by
  have e : quat (ImaginaryQuaternion.im (g : ℍ)) = (g : ℍ) - ((g : ℍ).re : ℍ) := by ext <;> simp
  rw [mem_fixed, ad_eq_iff, e, mul_sub, sub_mul, Quaternion.coe_commutes, sub_left_inj]

theorem im_ne_zero {g : Sp1} (hg : g ≠ 1) (hg' : g ≠ -1) : ImaginaryQuaternion.im (g : ℍ) ≠ 0 := by
  intro h
  have e : quat (ImaginaryQuaternion.im (g : ℍ)) = (g : ℍ) - ((g : ℍ).re : ℍ) := by ext <;> simp
  rw [h, map_zero, eq_comm, sub_eq_zero] at e
  have hs : (g : ℍ).re ^ 2 = 1 := by
    have := g.normSq_coe
    rw [e] at this
    simpa [Quaternion.normSq_def'] using this
  rcases sq_eq_one_iff.mp hs with r | r
  · exact hg (ext (by rw [e,r]; simp))
  · exact hg' (ext (by rw [e,r]; simp))

theorem fixed_eq {g : Sp1} (hg : g ≠ 1) (hg' : g ≠ -1) :
    fixed g = ℝ ∙ ImaginaryQuaternion.im (g : ℍ) := by
  apply le_antisymm
  · intro v hv
    let w := ImaginaryQuaternion.im (g : ℍ)
    have hc : Commute (quat w) (quat v) := (mem_fixed_comm ..).mp hv
    have hn : quat w ≠ 0 :=
      fun e => im_ne_zero hg hg' (quat_injective (by rw [map_zero]; exact e))
    let a := quat v * (quat w)⁻¹
    have ha : a = a.re := Quaternion.star_eq_self.mp (by
      simp [a, hc.inv_left₀.eq])
    refine Submodule.mem_span_singleton.mpr ⟨a.re, quat_injective ?_⟩
    rw [map_smul, ← Quaternion.coe_mul_eq_smul, ← ha]
    exact inv_mul_cancel_right₀ hn _
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ((mem_fixed_comm ..).mpr rfl)

theorem finrank_fixed_le_one {g : Sp1} (hg : g ≠ 1) (hg' : g ≠ -1) :
    Module.finrank ℝ (fixed g) ≤ 1 := by
  rw [fixed_eq hg hg']
  simpa using (finrank_span_le_card (R := ℝ) {ImaginaryQuaternion.im (g : ℍ)})

end Sp1

end Yamabe.Monopole

end

end OAI
