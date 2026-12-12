module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville

/-!
# Binomial translation of holomorphic Taylor coefficients
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence

open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℂ → E} {x y : ℂ} {r : ℝ}

/-- Normalized derivative. -/
def tcoeff (f : ℂ → E) (x : ℂ) (n : ℕ) :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n f x

open Filter Topology

theorem tcoeff_congr {g : ℂ → E} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    tcoeff f x n = tcoeff g x n := by
  rw [tcoeff, tcoeff, h.iteratedDeriv_eq]

variable [CompleteSpace E]

theorem hasSum_tcoeff_shift (hf : DifferentiableOn ℂ f (ball x r))
    (hy : y ∈ ball x r) (i : ℕ) :
    HasSum (fun j => ((j.choose i : ℂ) * (y - x) ^ (j - i)) • tcoeff f x j)
      (tcoeff f y i) := by
  have hd : DifferentiableOn ℂ (iteratedDeriv i f) (ball x r) := by
    intro z hz
    refine AnalyticAt.differentiableAt ?_ |>.differentiableWithinAt
    induction i with
    | zero =>
      rw [iteratedDeriv_zero]
      exact hf.analyticAt (isOpen_ball.mem_nhds hz)
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  refine (hasSum_nat_add_iff' i).mp ?_
  rw [Finset.sum_eq_zero (by
    intro j hj; rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero,
      zero_mul, zero_smul]), sub_zero]
  refine ((Complex.hasSum_taylorSeries_on_ball hd hy).const_smul (i.factorial : ℂ)⁻¹).congr_fun ?_
  intro j
  simp only [Nat.add_sub_cancel, tcoeff, iteratedDeriv_eq_iterate, smul_smul,
    Function.iterate_add_apply]
  congr 1
  have hn (m : ℕ) : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hn]
  rw [← Nat.add_choose_mul_factorial_mul_factorial]
  simp only [Nat.cast_mul]
  ring

theorem norm_tcoeff_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    {C : ℝ} (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖tcoeff f x n‖ ≤ C / r ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  rw [tcoeff, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀]
  · rwa [← mul_div_assoc]
  exact_mod_cast n.factorial_pos

end OAI.NumberTheory.Transcendence
