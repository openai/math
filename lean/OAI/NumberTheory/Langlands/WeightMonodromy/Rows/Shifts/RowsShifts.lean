module

public import OAI.LinearAlgebra.Langlands.Vector
public import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.PowerBasis
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Cyclic shifts

Generalization of the cyclic-row arguments. It suffices to have a
spanning row family, one shift made linear, and right translations. E.g.
rows projected onto the active slots still have this structure.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows
open Module Polynomial

structure Shifts (G K ι : Type) [Group G] [Field K] where
  row : G → ι → K
  span_row : Submodule.span K (Set.range row) = ⊤
  g : G
  act : End K (ι → K)
  act_row (h) : act (row h) = row (g * h)
  right : G → End K (ι → K)
  right_row (h k) : right k (row h) = row (h * k)

namespace Shifts

open LinearAlgebra.Langlands

variable {G K ι : Type} [Group G]

section
variable [Field K] (R : Shifts G K ι)

theorem pow_row (k : ℕ) (h : G) : (R.act ^ k) (R.row h) = R.row (R.g ^ k * h) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', End.mul_apply, ih, act_row, pow_succ', mul_assoc]

theorem aeval_row (f : K[X]) (h : G) :
    aeval R.act f (R.row h) =
      ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j • R.row (R.g ^ j * h) := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, map_sum, LinearMap.sum_apply]
  simp only [map_mul, aeval_C, aeval_X_pow, ← Algebra.smul_def, LinearMap.smul_apply, R.pow_row]

theorem right_aeval (f : K[X]) (h k : G) :
    R.right k (aeval R.act f (R.row h)) = aeval R.act f (R.row (h * k)) := by
  simp only [aeval_row, map_sum, map_smul, right_row, mul_assoc]

theorem aeval_ne {f : K[X]} (hf : aeval R.act f ≠ 0) (h : G) :
    aeval R.act f (R.row h) ≠ 0 := by
  intro ne
  apply hf
  refine LinearMap.ext_on_range R.span_row fun k ↦ ?_
  rw [← mul_inv_cancel_left h k, ← right_aeval, ne, map_zero, LinearMap.zero_apply]

theorem linearIndependent_shift (h : G) :
    LinearIndependent K (fun i : Fin (minpoly K R.act).natDegree ↦
      R.row (R.g ^ (i : ℕ) * h)) := by
  refine Fintype.linearIndependent_iff.mpr (fun c hc ↦ ?_)
  apply Fintype.linearIndependent_iff.mp (linearIndependent_pow (K := K) R.act) c
  refine LinearMap.ext_on_range R.span_row (fun x ↦ ?_)
  have := congrArg (R.right (h⁻¹ * x)) hc
  simpa only [map_sum, map_smul, R.right_row, mul_assoc, mul_inv_cancel_left, map_zero,
    LinearMap.sum_apply, LinearMap.smul_apply, R.pow_row, LinearMap.zero_apply] using this

variable [Fintype ι]

theorem row_shift_sum (h : G) (k : ℕ) :
    R.row (R.g ^ k * h) =
      ∑ i : Fin (minpoly K R.act).natDegree,
        (X ^ k %ₘ minpoly K R.act).coeff i • R.row (R.g ^ (i : ℕ) * h) := by
  let q := minpoly K R.act
  have hq : q.Monic := minpoly.monic (LinearMap.isIntegral _)
  let p := X ^ k %ₘ q
  have hp : p = ∑ i : Fin q.natDegree, C (p.coeff i) * X ^ (i : ℕ) := by
    by_cases h : p = 0
    · simp [h]
    rw [← Finset.sum_range (f := fun i ↦ C (p.coeff i) * X ^ i)]
    have : p.degree < q.degree := degree_modByMonic_lt (X ^ k) hq
    rw [degree_eq_natDegree h, degree_eq_natDegree hq.ne_zero] at this
    exact p.as_sum_range_C_mul_X_pow' (WithBot.coe_lt_coe.mp this)
  have hpa : aeval R.act p = R.act ^ k := by
    unfold p
    rw [aeval_modByMonic_eq_self_of_root (show aeval R.act q = 0 from minpoly.aeval ..),
      map_pow, aeval_X]
  rw [hp, map_sum] at hpa
  have := LinearMap.congr_fun hpa.symm (R.row h)
  simpa only [map_mul, aeval_C, aeval_X_pow, ← Algebra.smul_def, R.pow_row,
    LinearMap.sum_apply, LinearMap.smul_apply] using this

end

variable [Fintype ι] [NormedField K] (R : Shifts G K ι)

/-- Uniformly bounded duals to the cyclic rows; transport by right translation. -/
theorem bounded_dual_shift [IsUltrametricDist K] (nr : ∀ k v, ‖R.right k v‖ ≤ ‖v‖) :
    ∃ C : ℝ, ∀ (h : G) (i : Fin (minpoly K R.act).natDegree),
      ∃ v : ι → K, ‖v‖ ≤ C ∧
        ∀ j : Fin (minpoly K R.act).natDegree,
          R.row (R.g ^ (j : ℕ) * h) ⬝ᵥ v = if j = i then 1 else 0 := by
  let b := Pi.basisFun K (Fin (minpoly K R.act).natDegree)
  let f := b.constr K fun j ↦ R.row (R.g ^ (j : ℕ) * 1)
  have inj : Function.Injective f :=
    Basis.injective_constr_of_linearIndependent b (R.linearIndependent_shift 1)
  obtain ⟨t, ht⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have ht' (j : Fin _) : t (R.row (R.g ^ (j : ℕ) * 1)) = b j := by
    simpa [f] using LinearMap.congr_fun ht (b j)
  refine ⟨‖fun i ↦ dotAdj t (b i)‖, fun h i ↦
    ⟨dotAdj (R.right h⁻¹) (dotAdj t (b i)), ?_, fun j ↦ ?_⟩⟩
  · exact (norm_dotAdj_le _ (nr _) _).trans
      (norm_le_pi_norm (fun k ↦ dotAdj t (b k)) i)
  · rw [dot_dotAdj, dot_dotAdj, R.right_row, mul_assoc, mul_inv_cancel, ht']
    unfold b
    rw [basisFun_dot, Pi.basisFun_apply, Pi.single_apply]

end Shifts
end OAI.NumberTheory.Langlands.WeightMonodromy.Rows
