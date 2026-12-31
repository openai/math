module

public import OAI.NumberTheory.Langlands.Price.Contact

/-!
# Improving the contact bound
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Price.Touch

open Polynomial Metric

/-- To improve the charge bound by δ, it suffices to rule out
a near-pure object with the residual coefficient estimate. -/
def Rule (D : ℕ) (K B : ℝ) : Prop :=
  ∀ {C : TriCat.{0}} {P : ℂ → Price C} {W : ℂ → C → ℂ} {z : ℂ} {δ : ℝ},
    ‖z‖ ≤ 1 → (∀ w ∈ closedBall z (1/16), Driven P w K (W w)) →
    0 ≤ δ → δ ≤ 1/2 →
    (0 < δ → ∀ (X : C) (u : ℂ), 0 < (P z).mass X → (P z).mass X ≤ 2 * ‖(P z).Z X‖ → ‖u‖ = 1 →
      (∀ (p : ℂ[X]), p.natDegree ≤ D →
        (∀ w ∈ closedBall z (1/16), p.eval w = W w X - u * (P w).Z X) →
        ∀ k, ‖p.coeff k‖ ≤ B*δ*(P z).mass X) → False) →
    ∀ X, ‖W z X‖ ≤ (1-δ)*(P z).mass X

private lemma rotate (z w : ℂ) (zp : 0 < ‖z‖) (wp : 0 < ‖w‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖w - u*z‖ = |‖w‖ - ‖z‖| := by
  let t := w / ‖w‖
  have one : ‖t‖ = 1 := by simp [t,wp.ne']

  refine ⟨t * ‖z‖ / z, by simp [one,zp.ne'], ?_⟩
  rw [div_mul_cancel₀ _ (norm_pos_iff.mp zp)]
  conv_lhs => rw [show w = t * ‖w‖ from (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr wp.ne')).symm]
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, one, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma rule (D : ℕ) (K : ℝ) (kp : 0 < K) : ∃ B > 0, Rule D K B := by
  obtain ⟨B,b,h⟩ := estimate D K kp
  refine ⟨B,b,?_⟩
  intro C P W z δ zn f dp d no
  have k := f z (mem_closedBall_self (by norm_num))
  rcases dp.eq_or_lt with rfl | dp
  · simpa using k.unit
  have e : (P z).BddCharge (W z) := ⟨k.charge,1,zero_le_one,by simpa using k.unit⟩
  refine e.expense.at_best (e.expense.best_le_test (cutSubadd_norm k.charge)
    (by linarith) (sub_lt_self 1 dp) ?_)
  intro X m l
  by_contra! gt
  have j := mul_le_mul_of_nonneg_right d m.le
  obtain ⟨u,un,v⟩ := rotate ((P z).Z X) (W z X) (by linarith) (by linarith)
  apply no dp X u m (by linarith) un
  intro p dg eq i
  rw [mul_assoc]
  refine h zn f un dg eq m (by linarith) (mul_pos dp m) (by linarith) ?_ i
  rw [eq _ (mem_closedBall_self (by norm_num)), v, abs_le]
  constructor
  · linarith [(P z).norm_Z_le_mass X]
  · linarith [k.unit X]

end OAI.NumberTheory.Langlands.Price.Touch
