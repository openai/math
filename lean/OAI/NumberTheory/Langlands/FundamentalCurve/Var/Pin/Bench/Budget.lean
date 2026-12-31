module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Branch

/-!
Refinement variance budget through perturbation by the fee twice.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin
open Kite
open scoped ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ}
variable {J : Type} [Fintype J]

namespace Bench

variable {b : Bench L} (h : b.Ready)
variable {F : FlagChain L n} {B T D δ p : ℝ} {V C : L}
variable (m : Bin F b.reg (b.raised B C) δ)

private lemma toll_bound {w x y M : ℝ} (hM : 0 ≤ M) (hD : 0 < D) :
    D^2 * (w - M*y^2) - 2*D*toll D M x y ≤ D^2*w := by
  unfold toll
  have he : D * (x^2 / D) = x^2 := mul_div_cancel₀ _ hD.ne'
  linarith only [congrArg (M * ·) he, mul_nonneg hM (sq_nonneg (x-D*y)),
    mul_nonneg hM (sq_nonneg x)]

include h m in
lemma budget (hD : 0 < D) :
    (∀ i, (b.branch F i).w ≠ ∞) ∧
    D^2 * ∑ i, (b.branch F i).w.toReal - 2*D * ∑ i, b.loss F D i ≤
      D^2 * (4 * b.w.toReal + 6 * B^2 * rk (⊤ : L)) := by
  have glob := (perturb (e := b.raised B C) h.finite B C rfl).2

  have cell (i) : cellD b.v (F.le i) =
      fun x => cellD (b.raised B C) (F.le i) x + fee (-B) (project F i C) x := by
    funext x
    rw [cell_raised]
    unfold fee
    ring
  have fr (i) := perturb (m.finite i) _ _ (cell i)
  refine ⟨fun i => (cash_value (fr i).1).1.ne, ?_⟩
  calc
    _ ≤ ∑ i, D^2 * (2 * ((cellFuel b.reg (b.raised B C) (F.le i)).toReal +
        (-B)^2 * F.mass i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      change D^2 * (cash F b.reg b.v i).toReal - _ ≤ _
      rw [(cash_value (fr i).1).2]
      exact (toll_bound (F.mass_nonneg i) hD).trans
        (mul_le_mul_of_nonneg_left (fr i).2 (sq_nonneg D))
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, m.add,
        ← Finset.mul_sum, F.sum_mass]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
      unfold w
      linarith only [glob]

include m in
lemma residual_bound (hB : 0 < B) :
    ∑ i, (b.branch F i).residual B (project F i C) ≤ 2*δ + δ/B := by
  simp_rw [residual, tilt_branch]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  exact add_le_add (mul_le_mul_of_nonneg_left m.low (by norm_num))
    (div_le_div_of_nonneg_right m.quiet hB.le)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Bench
