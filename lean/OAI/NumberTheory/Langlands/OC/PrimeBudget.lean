module

public import OAI.NumberTheory.Langlands.OCGlobal
import OAI.NumberTheory.Langlands.OC.Splitting
import OAI.NumberTheory.Langlands.OC.BudgetBasic
import OAI.NumberTheory.Langlands.PlacesBasic

/-!
Budget for ordinary scalar powers (prime calibration).
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


theorem power_budget {s : Scale} {F : LField} {x : F} (hx : x ≠ 0)
    {n : s.ι → ℕ} {a : ℝ}
    (hn : Tendsto (fun i => (n i : ℝ) / s.K i) s.U (𝓝 a)) (v : Place F) :
    ∃ m, (Mat.scalar (fun i => x ^ n i)).Budget m ∧
      m.coeff v = a * Real.log (v.abv x) := by
  classical
  have h := eventually_cofinite.mp (Place.eventually_abv_eq_one hx)
  refine ⟨_, Mat.budget_sum_single rfl (insert v h.toFinset)
    (fun w => a * Real.log (w.abv x)) ?_ ?_, Divisor.coeff_sum_single _ _ _ _ (by simp)⟩
  · intro w _ r hr
    filter_upwards [(hn.mul_const _).eventually (ge_mem_nhds hr)] with i hi _ _
    have hp : 0 < w.abv x := (w.abv.pos_iff ..).mpr hx
    rw [Mat.norm_atPlace, Mat.scalar_apply, map_pow, ← Real.log_le_log_iff (by positivity)
      (by positivity), Real.log_exp, Real.log_pow, ← div_le_iff₀ (s.cast_K_pos i),
      mul_div_right_comm]
    exact hi
  · refine .of_forall fun i w hw _ _ => ?_
    simp at hw
    rw [Mat.scalar_apply, map_pow, hw.2, one_pow]

theorem prime_budget (s : Scale) (p : Nat.Primes) (h : ℝ) (hh : 0 < h) :
    ∃ m, (primeScalar s p h).Budget m ∧ m.coeff (.finite (botPrime p)) = -h := by
  have hp := p.prop.one_lt
  have hl := Real.log_pos (show (1:ℝ) < p.val by exact_mod_cast hp)
  let n i := ⌈h * s.K i / Real.log p.val⌉₊
  have hn : Tendsto (fun i => (n i : ℝ) / s.K i) s.U (𝓝 (h / Real.log p.val)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun i => h / Real.log p.val + 1 / s.K i) ?_ ?_ ?_
    · simpa using (s.grows_cast_K.const_div_atTop 1).const_add (h / Real.log p.val)
    · intro i
      rw [le_div_iff₀ (s.cast_K_pos i), div_mul_eq_mul_div]
      exact Nat.le_ceil _
    · intro i
      rw [div_le_iff₀ (s.cast_K_pos i), add_mul, div_mul_cancel₀ _ (s.cast_K_pos i).ne',
        div_mul_eq_mul_div]
      exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨m, hb, he⟩ := power_budget (x := (p.val : (⊥ : LField))) (by
    exact_mod_cast p.prop.ne_zero) hn (.finite (botPrime p))
  refine ⟨m, hb, ?_⟩
  have hq := (botPrime p).abv_p
  rw [botP] at hq
  rw [he, hq, Real.log_inv, mul_neg, div_mul_cancel₀ _ hl.ne']

end OAI.NumberTheory.Langlands.OC
