module

public import OAI.NumberTheory.Langlands.OC.Mat.BudgetSize
import OAI.NumberTheory.Langlands.OC.SmithFactors

/-!
# Product formula estimate for minors

At an individual place, any nonzero minor of an admissible
matrix has normalized log ≥ −C times its width.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


namespace Mat

open Real Divisor

variable {s : Scale} {F : LField}

private def extra : Point F
  | .finite _ => 0
  | .infinite _ => 1

private theorem extra_finite : (Function.support (extra (F := F))).Finite := by
  apply (Set.finite_range Place.infinite).subset
  rintro (_|v) h
  · exact absurd rfl h
  · exact ⟨v,rfl⟩

private theorem det_upper (w : Place F) {k : ℝ} (hk : 0 < k)
    {r : ℕ} (hr : r ≤ exp k)
    (A : Matrix (Fin r) (Fin r) F) {d : ℝ} (h : ∀ i j, w.abv (A i j) ≤ exp (d*k))
    (hn : A.det ≠ 0) :
    log (w.abv A.det) / k ≤ r * (|d| + extra w) := by
  rw [← w.norm_algebraMap, div_le_iff₀ hk, log_le_iff_le_exp
    (norm_pos_iff.mpr ((map_ne_zero _).mpr hn)), RingHom.map_det, mul_assoc, exp_nat_mul,
    add_mul, exp_add, mul_pow]
  have b (i j) : ‖(algebraMap _ w.Comp).mapMatrix A i j‖ ≤ exp (|d| * k) := by
    change ‖algebraMap _ w.Comp (A i j)‖ ≤ _
    rw [Place.norm_algebraMap]
    exact (h i j).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_abs_self d) hk.le))
  cases w
  · simpa [extra] using norm_det_ultra b
  · apply (norm_det_all b).trans
    simp only [Fintype.card_fin, extra, one_mul]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hr r)
    exact_mod_cast Nat.factorial_le_pow r

private theorem det_lower (v : Place F) (i : s.ι) (d : Point F)
    (hd : Raster (s.K i) d) {C : ℝ} (bd : total |d| ≤ C)
    (r : ℕ) (hr : r ≤ exp (s.K i))
    (A : Matrix (Fin r) (Fin r) F) (h : ∀ (w : Place F) i' j, w.abv (A i' j) ≤ exp (d w * s.K i))
    (hn : A.det ≠ 0) :
    -((C + total (extra (F := F))) / v.weight) * r ≤ log (v.abv A.det) / s.K i := by
  let x : s.ι → F := fun _ ↦ A.det
  let a := (scalar x).logSize i
  have ha : HasSum (fun w ↦ w.weight * a w) 0 := by
    rw [← total_logSize_scalar x i]
    exact (total_summable ((scalar x).raster_logSize i).finite).hasSum
  have g := ((((total_summable hd.abs.finite).hasSum.add
    (total_summable extra_finite).hasSum).mul_left (r : ℝ))).sub ha
  have b : - (v.weight * a v) ≤ r * (C + total (extra (F := F))) := by
    refine le_trans ?_ ((le_hasSum g v ?_).trans ?_)
    · have e : 0 ≤ extra v := by cases v <;> simp [extra]
      have hv := v.weight_pos
      rw [Pi.abs_apply, le_sub_iff_add_le, neg_add_cancel]
      positivity
    · intro w _
      have t : a w ≤ r * (|d w| + extra w) := by
        rw [show a w = _ from logSize_scalar x i w]
        exact det_upper w (s.cast_K_pos i) hr A (h w) hn
      rw [Pi.abs_apply, ← mul_add, mul_left_comm, sub_nonneg]
      exact mul_le_mul_of_nonneg_left t w.weight_pos.le
    · rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (add_le_add_left bd _) (by positivity)
  rw [← neg_div, div_mul_eq_mul_div, div_le_iff₀ v.weight_pos]
  change _ ≤ log (v.abv (x i)) / _ * _
  rw [← logSize_scalar x i v]
  linarith

theorem Admissible.minor_bound {X Y : Space s} {M : Mat X Y F} (h : M.Admissible) (v : Place F) :
    ∃ C : ℝ, ∀ᶠ i in s.U, ∀ r : ℕ, r ≤ Fintype.card (X.basis i) →
      ∀ (y : Fin r → Y.basis i) (x : Fin r → X.basis i),
      ((M i).submatrix y x).det ≠ 0 →
      -C * r ≤ log (v.abv ((M i).submatrix y x).det) / s.K i := by
  obtain ⟨_,_,d,hd,fit⟩ := h
  obtain ⟨C,b⟩ := hd.valid.bound
  refine ⟨(C + total (extra (F := F))) / v.weight, ?_⟩
  filter_upwards [fit, hd.valid.raster, b, X.eventually_card_le_exp one_pos]
    with i f t c e r hr y x z
  rw [one_mul] at e
  exact det_lower v i (d i) t c r ((Nat.cast_le.mpr hr).trans e)
    _ (fun w _ _ ↦ f w _ _) z

end Mat

end OAI.NumberTheory.Langlands.OC
