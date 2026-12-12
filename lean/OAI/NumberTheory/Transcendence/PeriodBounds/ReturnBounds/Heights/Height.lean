module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.HilbertWindows
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support

/-!
# Affine height after polynomial evaluation

ReturnBounds (credits: see Window).

Modified from OAI.NumberTheory.Transcendence.IteratedPeriods.N.Height.Root (`eval_affine`),
OAI.NumberTheory.Transcendence.IteratedPeriods.N.Interpolation.Grid (`local_bound`) and
Arith.AlgHeight.Mv (`card_support_exp`). Here with a sharper
support loss (log(1+d) instead of d, per variable). The former
estimates in turn have precedents in OAI.NumberTheory.Transcendence.Exponential.Transfer.Continuation
and OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Project.
-/

public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Arith Emb Real MvPolynomial
open scoped MvPolynomialNorm

variable {σ κ K : Type} [Finite σ] {D B : ℝ}

/-- Cardinality bound in log scale. -/
theorem poly_support_exp {R : Type} [CommSemiring R] {P : MvPolynomial σ R}
    (hdP : P.totalDegree ≤ D) :
    P.support.card ≤ exp (Nat.card σ * log (1 + D)) := by
  cases nonempty_fintype σ
  have hD := (Nat.cast_nonneg _).trans hdP
  rw [exp_nat_mul, exp_log (by positivity), Nat.card_eq_fintype_card]
  refine (Nat.cast_le.mpr P.card_support_le).trans ?_
  push_cast
  rw [add_comm 1]
  gcongr

theorem CoeffBound.norm_le_sharp {P : MvPolynomial σ ℤ}
    (h : CoeffBound B P) (hdP : P.totalDegree ≤ D) :
    ‖P‖ ≤ exp (B + Nat.card σ * log (1 + D)) := by
  rw [norm_eq_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ fun m _ => h m).trans ?_
  rw [nsmul_eq_mul, mul_comm, exp_add]
  exact mul_le_mul_of_nonneg_left (poly_support_exp hdP) (exp_pos _).le

theorem CoeffBound.norm_le {P : MvPolynomial σ ℤ}
    (h : CoeffBound B P) :
    ‖P‖ ≤ exp (B + (Nat.card σ : ℝ) * (P.totalDegree : ℝ)) := by
  refine (h.norm_le_sharp le_rfl).trans ?_
  gcongr
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  simp

/-- Joint estimate. As usual one need only check finite range to
interpret heights (e.g. if using for polynomial coefficients). -/
theorem height_polys [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (hd : 0 ≤ D) (hb : 0 ≤ B)
    (P : κ → MvPolynomial σ ℤ)
    (hdP : ∀ i, ((P i).totalDegree : ℝ) ≤ D) (hcP : ∀ i, CoeffBound B (P i))
    (x : σ → K) :
    affineHeight (fun i => aeval x (P i)) ≤
      D * affineHeight x + B + Nat.card σ * log (1 + D) := by
  rw [add_comm, add_comm _ B]
  have lg := log_nonneg (le_add_of_nonneg_right (a := (1 : ℝ)) hd)
  have hx := Set.finite_range x
  apply ((budget_arch (by positivity)).add
    ((budget_arch hb).add ((budget_logsAff hx).mul hd))).aff
  intro v i
  change v.abv (eval₂ _ _ (P i)) ≤ _
  rw [eval₂_eq]
  refine v.abv_sum_le_of_card (poly_support_exp (hdP i)) fun m hm => ?_
  apply v.abv_mul_le (v.abv_intCast_le (hcP i m))
  refine (v.abv_prod_le fun j _ =>
    v.abv_pow_le (v.abv_le_exp_logsAff hx j) (m j)).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, exp_le_exp]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (le_totalDegree hm)).trans (hdP i)) (v.logsAff_nonneg hx)

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
