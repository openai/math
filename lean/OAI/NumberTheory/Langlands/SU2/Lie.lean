module

public import OAI.NumberTheory.Langlands.SU2.Torus
public import OAI.NumberTheory.Langlands.LieUnits
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential

/-!
# Lie algebra of SU(2)
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace SU2
open LieAlg
open scoped Quaternion
attribute [local instance 100] LieRing.ofAssociativeRing

def toUnits : SU2 →ₜ* ℍˣ where
  toMonoidHom := ({ toFun := (↑), map_one' := rfl, map_mul' := fun _ _ => rfl } :
    SU2 →* ℍ).toHomUnits
  continuous_toFun := Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr continuous_coe

private lemma units_inj : Function.Injective toUnits :=
  fun _ _ h => ext (congrArg Units.val h)

instance : IsCompactLie SU2 :=
  letI := IsMatrixLie.of_isClosedEmbedding toUnits.toMonoidHom
    (toUnits.continuous.isClosedEmbedding units_inj)
  IsLie.isCompactLie SU2

def vec : LieAlg SU2 →ₗ⁅ℝ⁆ ℍ :=
  (equivUnits ℍ).toLieHom.comp (LieAlg.map toUnits)

theorem vec_injective : Function.Injective vec :=
  (equivUnits ℍ).injective.comp (map_injective toUnits units_inj)

theorem coe_exp (x : LieAlg SU2) :
    ↑(exp x : SU2) = NormedSpace.exp (vec x) := by
  rw [show vec x = equivUnits ℍ (LieAlg.map toUnits x) from rfl, ← exp_units, exp_map]
  rfl

theorem vec_Ad (a : SU2) (x : LieAlg SU2) :
    vec (Ad a x) = a * vec x * ((a⁻¹ : SU2) : ℍ) := by
  change equivUnits ℍ (LieAlg.map toUnits _) = _
  rw [map_Ad, equivUnits_Ad]
  rfl

theorem re_vec (x : LieAlg SU2) : (vec x).re = 0 := by
  have h := norm_coe (exp x)
  rw [coe_exp, Quaternion.norm_exp, ← Real.exp_eq_exp_ℝ, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.exp_eq_one_iff] at h
  exact h

theorem exists_vec (q : ℍ) (hq : q.re = 0) : ∃ x, vec x = q := by
  let y := (equivUnits ℍ).symm q
  let g := expParam y
  have hm (t : Multiplicative ℝ) : (g t).val ∈ Metric.sphere (0 : ℍ) 1 := by
    change (exp (t.toAdd • y)).val ∈ _
    rw [mem_sphere_zero_iff_norm, exp_units, map_smul, LieEquiv.apply_symm_apply,
      Quaternion.norm_exp]
    simp [hq]
  let f : Multiplicative ℝ →ₜ* SU2 :=
    { toFun := fun t => ⟨_, hm t⟩
      map_one' := ext (congrArg Units.val (map_one g))
      map_mul' t s := ext (congrArg Units.val (map_mul g t s))
      continuous_toFun := isEmbedding_coe.continuous_iff.mpr
        (Units.continuous_val.comp g.continuous) }
  obtain ⟨x,hx⟩ := exists_exp_smul f
  have hy : LieAlg.map toUnits x = y := by
    apply eq_of_exp_smul
    intro t
    rw [← map_smul, exp_map, ← hx]
    exact Units.ext rfl
  exact ⟨x, by rw [vec, LieHom.comp_apply, hy]; exact (equivUnits ℍ).apply_symm_apply q⟩

/-- Log-direction associated with a purely imaginary unit. -/
def axis (a : SU2) : LieAlg SU2 :=
  Classical.epsilon fun x => vec x = a

theorem vec_axis {a : SU2} (ha : a.re = 0) : vec (axis a) = a :=
  Classical.epsilon_spec (exists_vec a ha)

theorem axis_conj {a : SU2} (ha : a.re = 0) (b : SU2) :
    axis (b * a * b⁻¹) = Ad b (axis a) :=
  vec_injective (by rw [vec_axis (by simpa), vec_Ad, vec_axis ha]; rfl)

theorem coe_exp_axis {a : SU2} (ha : a.re = 0) (t : ℝ) :
    ↑(exp (t • axis a) : SU2) = (Real.cos t : ℍ) + Real.sin t • (a : ℍ) := by
  rw [coe_exp, Quaternion.exp_of_re_eq_zero _ (re_vec _), map_smul, vec_axis ha,
    norm_smul, norm_coe, mul_one, Real.norm_eq_abs, smul_smul, Real.cos_abs]
  congr 2
  rcases lt_trichotomy t 0 with h|h|h
  · rw [abs_of_neg h, Real.sin_neg, neg_div_neg_eq]
    exact div_mul_cancel₀ _ h.ne
  · simp [h]
  · rw [abs_of_pos h, div_mul_cancel₀ _ h.ne']

theorem torus_exp (t : ℝ) : torus (Circle.exp t) = exp (t • axis i) := by
  apply ext
  rw [coe_torus, coe_exp_axis re_i]
  ext <;> simp [Circle.coe_exp, coe_i]

theorem exp_surjective : Function.Surjective (exp (G := SU2)) := by
  intro g
  obtain ⟨b,hb⟩ := isConj_iff.mp g.arccos_isConj
  rw [torus_exp, ← exp_Ad] at hb
  exact ⟨_,hb⟩

def realPart : ℍ →ₗ[ℝ] ℝ where
  toFun x := x.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_lieAlg : Module.finrank ℝ (LieAlg SU2) = 3 := by
  have h := realPart.finrank_range_add_finrank_ker
  have hk : realPart.ker = vec.toLinearMap.range := by
    ext q
    exact ⟨exists_vec q, by rintro ⟨x,rfl⟩; exact re_vec x⟩
  rw [hk, LinearMap.range_eq_top.mpr (show Function.Surjective realPart from
    fun r => ⟨(r : ℍ), rfl⟩), Quaternion.finrank_eq_four, finrank_top, Module.finrank_self,
    ← (LinearEquiv.ofInjective vec.toLinearMap vec_injective).finrank_eq] at h
  omega

theorem exists_Ad_axis_i (x : LieAlg SU2) :
    ∃ a : SU2, ‖vec x‖ • Ad a (axis i) = x := by
  by_cases hx : x = 0
  · exact ⟨1, by simp [hx]⟩
  have h : ‖vec x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (mt (map_eq_zero_iff vec vec_injective).mp hx)
  let b : SU2 := ⟨‖vec x‖⁻¹ • vec x, by simp [norm_smul, h]⟩
  have hb : b.re = 0 := by
    change (_ • vec x).re = (0 : ℝ)
    simp [re_vec]
  obtain ⟨a,ha⟩ := isConj_iff.mp (isConj_iff_re.mpr (re_i.trans hb.symm))
  refine ⟨a, vec_injective ?_⟩
  rw [map_smul, ← axis_conj re_i, ha, vec_axis hb]
  exact smul_inv_smul₀ h _

end OAI.NumberTheory.Langlands.SU2
