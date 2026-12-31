module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSHeat

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Small-coefficient test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace BS
open Real _root_.MeasureTheory Filter _root_.Topology

variable {F G : BS A}

private lemma exp_small {ε x : ℝ} (h : |x| ≤ min 1 ε) :
    exp x ≤ 1 + x + (1/2+ε) * x^2 := by
  obtain ⟨a,b⟩ := le_min_iff.mp h
  have r := (abs_le.mp (Real.exp_bound a (show 0 < 3 by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at r
  rw [pow_succ, sq_abs] at r
  nlinarith [abs_nonneg x, mul_le_mul_of_nonneg_left b (sq_nonneg x),
    mul_nonneg (sq_nonneg x) (abs_nonneg x)]

lemma heat_small (m : F.mean = G.mean) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ r in 𝓝 (0:ℝ),
      F.heat G r ≤ exp ((1/2+ε) * r^2 * F.d G ^ 2) := by
  obtain ⟨C,b⟩ := F.bounded_delta G
  have t : Continuous (fun r : ℝ => |r| * C) := by fun_prop
  filter_upwards [t.continuousAt (x := (0:ℝ)) |>.eventually (gt_mem_nhds
    (show |(0:ℝ)| * C < min 1 ε by simpa using e))] with r hr
  rw [heat_delta, d_sq_delta]
  have il : Integrable (fun x => r*x) (F.delta G) := (F.l1_delta G).const_mul r
  have hi : Integrable (fun x => 1 + r*x) (F.delta G) := (integrable_const _).add il
  have hj : Integrable (fun x => (1/2+ε) * r^2 * x^2) (F.delta G) :=
    (F.l2_delta G).integrable_sq.const_mul _

  calc
    _ ≤ ∫ x, 1 + r*x + (1/2+ε) * r^2 * x^2 ∂F.delta G := by
      apply integral_mono_ae (integrable_exp_delta ..) (hi.add hj)
      filter_upwards [b] with x hx
      have h : |r*x| ≤ min 1 ε := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans hr.le
      dsimp
      refine (exp_small h).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [integral_add hi hj, integral_add (integrable_const _) il, integral_const_mul,
        integral_const_mul, integral_delta, m, sub_self, mul_zero, add_zero, add_comm]
      simpa using add_one_le_exp ((1/2+ε) * r^2 * ∫ x, x^2 ∂F.delta G)

lemma heat_coeff (m : F.mean = G.mean) {c r : ℝ}
    (h : r^2 * F.d G ^ 2 / 2 < c) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t →
      (F.scale t).heat (G.scale t) r ≤ exp (c*t^2) := by
  have f : Continuous (fun ε : ℝ => (1/2+ε) * r^2 * F.d G ^ 2) := by fun_prop
  have u := f.continuousAt (x := (0:ℝ)) |>.eventually (gt_mem_nhds
    (show (1/2+0)*r^2*F.d G ^ 2 < c by linarith))
  obtain ⟨ε,e,v⟩ := (frequently_gt_nhds (0:ℝ) |>.and_eventually u).exists
  have tr : Tendsto (fun t => r*t) (𝓝 0) (𝓝 0) :=
    by simpa using (tendsto_const_nhds (x := r)).mul (tendsto_id (x := (𝓝 (0:ℝ))))
  filter_upwards [tr.eventually (heat_small m e)] with t q ht
  rw [heat_scale _ _ ht]
  refine q.trans (exp_le_exp.mpr ?_)
  change (1/2+ε) * r^2 * F.d G ^ 2 < c at v
  linarith [mul_le_mul_of_nonneg_right v.le (sq_nonneg t)]

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
