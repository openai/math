module

public import OAI.Yamabe.E4.Quaternion
public import OAI.Yamabe.Monopole.RotationGroup
public import OAI.Yamabe.Monopole.QuaternionBasic
import Mathlib.Analysis.Normed.Module.Connected

namespace OAI

/-! The spin action. -/

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.Monopole
open scoped Quaternion
open Function

/-- Positive and negative factors, in that order. -/
abbrev Spin4 := Sp1 × Sp1

namespace Spin4

lemma pathConnectedSpace : PathConnectedSpace Spin4 := by
  have : PathConnectedSpace Sp1 := by
    have hr : 1 < Module.rank ℝ ℍ := by
      rw [← Module.finrank_eq_rank, ← E4.quat.toLinearEquiv.finrank_eq, E4.finrank]
      norm_num
    exact isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hr 0 zero_le_one)
  infer_instance

def act (s : Spin4) : E4 ≃ₗᵢ[ℝ] E4 := by
  let f : E4 →ₗᵢ[ℝ] E4 := {
    toFun x := E4.quat.symm (s.2 * E4.quat x * star (s.1 : ℍ))
    map_add' := by intros; rw [map_add, mul_add, add_mul, map_add]
    map_smul' := by intros; rw [map_smul, mul_smul_comm, smul_mul_assoc, map_smul]; rfl
    norm_map' := by
      intro x
      change ‖E4.quat.symm _‖ = _
      simp
  }
  exact LinearIsometryEquiv.ofSurjective f (f.toLinearMap.surjective_of_injective f.injective)

lemma act_apply (s : Spin4) (x : E4) :
    act s x = E4.quat.symm (s.2 * E4.quat x * star (s.1 : ℍ)) := rfl

lemma act_one : act 1 = 1 := by
  apply LinearIsometryEquiv.ext; intro x
  simp [act_apply]

lemma continuous_act : Continuous (fun s =>
    (act s).toContinuousLinearEquiv.toContinuousLinearMap) := by
  rw [continuous_clm_apply]
  intro x
  change Continuous (fun s => act s x)
  simp only [act_apply]
  fun_prop

lemma det_pos (s : Spin4) : 0 < SO4.determinant (act s) := by
  have := pathConnectedSpace
  have h : Continuous (fun s => SO4.determinant (act s)) :=
    ContinuousLinearMap.continuous_det.comp continuous_act
  by_contra! hn
  obtain ⟨t, ht⟩ := intermediate_value_univ s 1 h ⟨hn, by simp [act_one]⟩
  simpa [ht] using SO4.abs_determinant (act t)

/-- Covering homomorphism. -/
def coverHom : Spin4 →* SO4 where
  toFun s := SO4.mk (act s) (det_pos s)
  map_one' := SO4.ext act_one
  map_mul' s t := by
    apply SO4.ext
    change act (s * t) = act s * act t
    apply LinearIsometryEquiv.ext; intro x
    simp [act_apply, mul_assoc]

@[fun_prop] lemma continuous_coverHom : Continuous coverHom :=
  SO4.isEmbedding_mat.continuous_iff.mpr continuous_act

/-- Spin action and equivariance of the chiral symbol. -/
lemma quat_coverHom (s : Spin4) (x : E4) :
    E4.quat (SO4.val (coverHom s) x) =
    s.2 * E4.quat x * star (s.1 : ℍ) :=
  E4.quat.apply_symm_apply _

@[simp] lemma coverHom_neg (s : Spin4) : coverHom (-s) = coverHom s := by
  apply SO4.ext
  apply LinearIsometryEquiv.ext; intro x
  apply E4.quat.injective
  simp [quat_coverHom]

open scoped InnerProductSpace

/-! ### Surjectivity via generation by reflections -/

lemma quat_reflection (v : E4) (hv : ‖v‖ = 1) (x : E4) :
    E4.quat ((ℝ ∙ v)ᗮ.reflection x) =
    -E4.quat v * star (E4.quat x) * E4.quat v := by
  have hv' : star (E4.quat v) * E4.quat v = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
    simp [hv]
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    hv, RCLike.ofReal_one, one_pow, div_one, two_smul, ← add_smul, ← two_mul, map_neg,
    map_sub, map_smul, ← E4.quat.inner_map_map, Quaternion.inner_def,
    ← Quaternion.coe_mul_eq_smul, ← Quaternion.self_add_star', star_mul, star_star,
    add_mul, mul_assoc (E4.quat x), hv']
  simp

private lemma reflection_normal (v : E4) (hv : v ≠ 0) :
    SO4.determinant (ℝ ∙ v)ᗮ.reflection = -1 ∧
    ∃ a : Sp1, ∀ x, E4.quat ((ℝ ∙ v)ᗮ.reflection x) =
      -(a : ℍ) * star (E4.quat x) * a := by
  constructor
  · change LinearMap.det _ = _
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one]
  · let u := ‖v‖⁻¹ • v
    have h := norm_ne_zero_iff.mpr hv
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, h]
    have he : ℝ ∙ u = ℝ ∙ v :=
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero h)) v
    have href := congrArg (fun p : Submodule ℝ E4 => pᗮ.reflection) he
    rw [← href]
    exact ⟨Sp1.mk (E4.quat u) (by simp [hu]), quat_reflection u hu⟩

private def Normal (f : E4 ≃ₗᵢ[ℝ] E4) : Prop :=
  ∃ a b : Sp1,
    (SO4.determinant f = 1 ∧ ∀ x, E4.quat (f x) = a * E4.quat x * b) ∨
    (SO4.determinant f = -1 ∧ ∀ x, E4.quat (f x) = a * star (E4.quat x) * b)

private lemma Normal.cons {f : E4 ≃ₗᵢ[ℝ] E4} (h : Normal f) (v : E4) :
    Normal ((ℝ ∙ v)ᗮ.reflection * f) := by
  by_cases hv : v = 0
  · have : (ℝ ∙ v)ᗮ.reflection = 1 := by
      apply LinearIsometryEquiv.ext; intro x
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hv]
      simp
    rwa [this, one_mul]
  obtain ⟨hd, u, hu⟩ := reflection_normal v hv
  obtain ⟨a, b, h⟩ := h
  refine ⟨-u * b⁻¹, a⁻¹ * u, ?_⟩
  rcases h with ⟨d,h⟩ | ⟨d,h⟩
  · right; simp [hd, d, hu, h, mul_assoc]
  · left; simp [hd, d, hu, h, mul_assoc]

private lemma normal (f : E4 ≃ₗᵢ[ℝ] E4) : Normal f := by
  obtain ⟨l, -, rfl⟩ := f.reflections_generate_dim
  induction l with
  | nil => exact ⟨1, 1, Or.inl (by simp)⟩
  | cons v l ih => rw [List.map_cons, List.prod_cons]; exact ih.cons v

theorem surjective_coverHom : Surjective coverHom := by
  intro R
  obtain ⟨a, b, ⟨_, h⟩ | ⟨d, _⟩⟩ := normal (SO4.val R)
  · refine ⟨(b⁻¹, a), ?_⟩
    apply SO4.ext
    apply LinearIsometryEquiv.ext
    intro x
    apply E4.quat.injective
    simp [quat_coverHom, h]
  · have : SO4.determinant (SO4.val R) = 1 := SO4.det R
    rw [this] at d; norm_num at d

instance : CompactSpace SO4 := surjective_coverHom.compactSpace continuous_coverHom

instance : PathConnectedSpace SO4 :=
  letI := pathConnectedSpace
  surjective_coverHom.pathConnectedSpace continuous_coverHom

/-! ### Extraction of spin factor and local lift -/

open Yamabe.E4 (quat)
local notation "b" => E4.basis

lemma sum_star_mul_mul (x : ℍ) :
    ∑ i, star (quat (b i)) * x * quat (b i) = ((4 * x.re : ℝ) : ℍ) := by
  rw [Fin.sum_univ_four]
  ext <;> simp
  ring

lemma sum_mul_mul_star (x : ℍ) :
    ∑ i, quat (b i) * x * star (quat (b i)) = ((4 * x.re : ℝ) : ℍ) := by
  rw [Fin.sum_univ_four]
  ext <;> simp
  ring

/-- Extract the positive spin factor times the real part of the negative. -/
def extract : (E4 →L[ℝ] E4) →L[ℝ] ℍ := LinearMap.toContinuousLinearMap {
  toFun A := (1/4:ℝ) • ∑ i, star (quat (A (b i))) * quat (b i)
  map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [← Finset.smul_sum]; rw [smul_comm]
}

lemma extract_coverHom (s : Spin4) :
    extract (SO4.mat (coverHom s)) = (s.2 : ℍ).re • (s.1 : ℍ) := by
  change (1/4:ℝ) • ∑ i, star (quat (SO4.val (coverHom s) (b i))) * quat (b i) = _
  simp only [quat_coverHom, star_mul, star_star, mul_assoc (s.1 : ℍ)]
  rw [← Finset.mul_sum, sum_star_mul_mul, Quaternion.re_star, Quaternion.mul_coe_eq_smul,
    smul_smul]
  ring_nf

@[simp] lemma extract_one : extract 1 = 1 := by simpa using extract_coverHom 1

lemma norm_extract {R : SO4} {s : Spin4} (h : coverHom s = R) (hs : 0 ≤ (s.2 : ℍ).re) :
    ‖extract (SO4.mat R)‖ = (s.2 : ℍ).re := by
  simp [← h, extract_coverHom, norm_smul, abs_of_nonneg hs]

lemma fst_eq {R : SO4} {s : Spin4} (h : coverHom s = R) (hs : 0 ≤ (s.2 : ℍ).re)
    (hn : extract (SO4.mat R) ≠ 0) :
    (s.1 : ℍ) = ‖extract (SO4.mat R)‖⁻¹ • extract (SO4.mat R) := by
  have hn' := norm_ne_zero_iff.mpr hn
  rw [norm_extract h hs] at hn' ⊢
  rw [← h, extract_coverHom, inv_smul_smul₀ hn']

lemma snd_eq {R : SO4} {s : Spin4} (h : coverHom s = R) :
    (s.2 : ℍ) = quat (SO4.mat R (quat.symm 1)) * (s.1 : ℍ) := by
  rw [← h, SO4.mat_apply, quat_coverHom, quat.apply_symm_apply, mul_one, mul_assoc,
    Quaternion.star_mul_self]
  simp

lemma exists_pick (R : SO4) : ∃ s, coverHom s = R ∧ 0 ≤ (s.2 : ℍ).re := by
  obtain ⟨s, rfl⟩ := surjective_coverHom R
  rcases le_total 0 (s.2 : ℍ).re with h|h
  · exact ⟨s,rfl,h⟩
  · exact ⟨-s,by simp [h]⟩

/-- Right inverse smooth near the identity. -/
def pick (R : SO4) : Spin4 := (exists_pick R).choose

@[simp] lemma coverHom_pick (R : SO4) : coverHom (pick R) = R := (exists_pick R).choose_spec.1

lemma pick_nonneg (R : SO4) : 0 ≤ ((pick R).2 : ℍ).re := (exists_pick R).choose_spec.2

lemma eq_one {s : Spin4} (h : coverHom s = 1) (hs : 0 ≤ (s.2 : ℍ).re) : s = 1 := by
  have h₁ : (s.1 : ℍ) = 1 := by simpa using fst_eq h hs (by simp)
  have h₂ : (s.2 : ℍ) = 1 := by rw [snd_eq h, h₁]; simp
  exact Prod.ext (Sp1.ext h₁) (Sp1.ext h₂)

@[simp] lemma pick_one : pick 1 = 1 := eq_one (coverHom_pick _) (pick_nonneg _)

theorem coverHom_eq_one (s : Spin4) : coverHom s = 1 ↔ s = 1 ∨ s = -1 := by
  constructor
  · intro h
    rcases le_total 0 (s.2 : ℍ).re with h'|h'
    · exact Or.inl (eq_one h h')
    · right
      have : -s = 1 := eq_one (by simp [h]) (by simpa)
      rw [← this, neg_neg]
  · rintro (rfl|rfl) <;> simp

lemma neg_one_mul' (s : Spin4) : -1 * s = -s := by ext <;> simp

theorem coverHom_eq (s t : Spin4) : coverHom s = coverHom t ↔ s = t ∨ s = -t := by
  rw [← div_eq_one, ← map_div, coverHom_eq_one, div_eq_one, div_eq_iff_eq_mul, neg_one_mul']

end Spin4
end Yamabe.Monopole

end

end OAI
