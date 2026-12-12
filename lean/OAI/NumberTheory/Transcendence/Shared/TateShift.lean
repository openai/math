module

public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import OAI.NumberTheory.Transcendence.Shared.TateAlgebra

/-!
# Shifting restricted power series
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology

namespace PowerSeries.Tate

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {r : ℝ}

instance : IsDomain (Tate K r) := Function.Injective.isDomain forget forget_injective

@[simp] lemma var_ne_zero : (var : Tate K r) ≠ 0 := by
  intro h
  simpa using congrArg forget h

variable [hr : Fact (0 < r)]

/-- Drop initial coefficients. -/
def shift (n : ℕ) : Tate K r →ₗ[K] Tate K r where
  toFun f := ⟨mk (fun i => coeff (i+n) (forget f)), by
    change IsRestricted r (mk _)
    apply (PowerSeries.isRestricted_iff' r _).mpr
    have hf := (PowerSeries.isRestricted_iff' r _).mp f.restricted
    have h := (hf.comp (tendsto_add_atTop_nat n)).div_const (r^n)
    simpa [Function.comp_def, pow_add, ← mul_assoc, hr.out.ne'] using h⟩
  map_add' f g := by
    apply forget_injective
    change mk (fun i => coeff (i+n) (forget (f + g))) = mk (fun i => coeff (i+n) (forget f)) +
      mk (fun i => coeff (i+n) (forget g))
    ext; simp
  map_smul' c f := by
    apply forget_injective
    change mk (fun i => coeff (i+n) (forget (c • f))) = c • mk (fun i => coeff (i+n) (forget f))
    ext; simp

@[simp] theorem coeff_shift (f : Tate K r) (n i : ℕ) :
    coeff i (forget (shift n f)) = coeff (i+n) (forget f) :=
  coeff_mk i (fun i => coeff (i+n) (forget f))

lemma norm_shift_le (f : Tate K r) (n : ℕ) :
    ‖shift n f‖ ≤ (r^n)⁻¹ * ‖f‖ := by
  refine norm_le_iff.mpr fun i => ?_
  rw [coeff_shift, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hr.out n), mul_assoc, ← pow_add]
  exact f.coeff_le _

@[fun_prop] lemma continuous_shift (n : ℕ) :
    Continuous (shift n : Tate K r → Tate K r) :=
  ((shift n).mkContinuous _ (fun f => norm_shift_le f n)).continuous

@[simp] theorem shift_mul_var_pow (f : Tate K r) (n : ℕ) :
    shift n (f * var^n) = f := by
  ext i
  rw [coeff_shift, map_mul, map_pow, forget_var, coeff_mul_X_pow]

theorem sum_add_shift_mul_var_pow (f : Tate K r) (n : ℕ) :
    (∑ i ∈ Finset.range n, coeff i (forget f) • var^i) + shift n f * var^n = f := by
  ext i
  simp only [map_add, map_sum, map_smul, map_pow, forget_var, map_mul, coeff_mul_X_pow',
    coeff_shift, coeff_X_pow]
  by_cases h : i < n
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h, Nat.sub_add_cancel (not_lt.mp h)]

theorem constant_add_shift_mul_var (f : Tate K r) :
    algebraMap K (Tate K r) (constantCoeff (forget f)) + shift 1 f * var = f := by
  simpa [Algebra.smul_def] using f.sum_add_shift_mul_var_pow 1

variable [CompleteSpace K]

theorem norm_eval_sub_le (f : Tate K r) {a b : K} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖eval ha f - eval hb f‖ ≤ (r⁻¹ * ‖f‖) * ‖a - b‖ := by
  have hab : ‖a-b‖ ≤ r := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha (by simpa))
  have eq := congrArg (eval hab) (constant_add_shift_mul_var (translate hb f))
  rw [map_add, constantCoeff_translate, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, map_mul, eval_var, eval_translate] at eq

  have eq' : eval ha f - eval hb f = eval hab (shift 1 (translate hb f)) * (a-b) := by
    rw [sub_eq_iff_eq_add', eq]; simp
  rw [eq', norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_eval_le _ _).trans ((norm_shift_le _ _).trans ?_))
    (norm_nonneg _)
  rw [pow_one]
  exact mul_le_mul_of_nonneg_left (norm_translate_le _ _) (inv_nonneg.mpr hr.out.le)

theorem continuous_eval_arg (f : Tate K r) :
    Continuous (fun a : {a : K // ‖a‖ ≤ r} => eval a.2 f) := by
  have hc : 0 ≤ r⁻¹ * ‖f‖ := by have := hr.out; positivity
  exact (LipschitzWith.of_dist_le_mul (K := ⟨_,hc⟩) fun a b => by
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]; exact f.norm_eval_sub_le ..).continuous

end PowerSeries.Tate
