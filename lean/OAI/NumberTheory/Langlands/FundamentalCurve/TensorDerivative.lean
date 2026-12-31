module

public import OAI.NumberTheory.Langlands.FundamentalCurve.TensorApprox
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Slope means via approximate gauges -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith _root_.MeasureTheory _root_.Filter
open scoped Ac _root_.Topology

variable {R S : Arith} {i j : TMap R S} [SlopeKit S] {v : S.Place}

public theorem deg_reduce_trace (v : S.Place) (a b : ℝ) (X : S.C) :
    S.deg (v.reduce a b X) = v.weight * ∫ e, e.trace X (b-a) ∂v.law := by
  rw [← v.weight_mul_len, ← v.integral_len (v.isLocal_reduce ..)]
  simp only [TraceKit.len_reduce]

private theorem derivative (v : S.Place) (X : S.C) :
    Tendsto (fun d => S.deg (v.reduce 0 d X) / d) (𝓝[>] 0)
      (𝓝 (v.weight * ∫ e, e.slope X 0 ∂v.law)) := by
  simp_rw [deg_reduce_trace, sub_zero, mul_div_assoc, ← integral_div]
  obtain ⟨C, p, hC, hp⟩ := S.cover' X
  have : IsBundle C := ⟨hC⟩
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => S.rk C)
    (.of_forall fun d => ((Place.Eval.continuous_trace v X d).div_const d).aestronglyMeasurable)
    ?_ (integrable_const _) (.of_forall fun e => e.tendsto_trace_div _)
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  refine .of_forall fun e => ?_
  rw [Real.norm_of_nonneg (div_nonneg (e.trace_nonneg ..) hd.le), div_le_iff₀ hd]
  exact (e.trace_bounds _ hd.le).2.trans (mul_le_mul_of_nonneg_right
    ((e.slope_le_of_epic hp 0).trans_eq (e.slope_bundle (Bundle.of _) _)) hd.le)

public theorem mean_eq {c : ℝ} (hc : 0 < c)
    (hi : ∀ A, S.rank (i.g A) = R.rank A)
    (hj : ∀ A, S.rank (j.g A) = R.rank A)
    (scale : ∀ X, S.deg (j.c X) = c * S.deg (i.c X))
    (approx : ∀ d ε, 0 < d → 0 < ε → ∃ g : Gauge R,
      g.Approx i v d ε ∧ g.Approx j v (c*d) ε) (X : R.C) :
    ∫ e, e.slope (i.c X) 0 ∂v.law = ∫ e, e.slope (j.c X) 0 ∂v.law := by
  have t : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have td : Tendsto (c * ·) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using t.const_mul c,
      mem_of_superset self_mem_nhdsWithin fun _ hx => mul_pos hc hx⟩
  apply mul_left_cancel₀ v.weight_pos.ne'
  refine tendsto_nhds_unique_of_eventuallyEq (derivative _ _) ((derivative _ _).comp td) ?_
  obtain ⟨C, p, hC, hp⟩ := R.cover' X
  have : IsBundle C := ⟨hC⟩
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  dsimp
  let r := (Bundle.of C).rank
  let D := S.deg (v.reduce 0 d (i.c X))
  let E := S.deg (v.reduce 0 (c*d) (j.c X))
  suffices h : |E-c*D| ≤ 0 by
    have : E = c * D := sub_eq_zero.mp (abs_nonpos_iff.mp h)
    change D/d = E/(c*d)
    rw [this, mul_div_mul_left _ _ hc.ne']
  have td' : Tendsto (fun ε => c * (r*ε) + r*ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((t.const_mul r).const_mul c).add (t.const_mul r)
  refine ge_of_tendsto td' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨g, h₁, h₂⟩ := approx d ε hd hε
  let A := S.deg (i.c (X ⊗ₒ g.U.quot))
  have i' : |A - g.B.rank * D| ≤ r * (ε * g.B.rank) :=
    h₁.tensor hi (C := Bundle.of C) hp hd.le
  have j' : |c*A - g.B.rank * E| ≤ r * (ε * g.B.rank) := by
    rw [← scale]
    exact h₂.tensor hj (C := Bundle.of C) hp (mul_pos hc hd).le
  apply le_of_mul_le_mul_left _ g.pos
  have e : g.B.rank * |E - c * D| = |g.B.rank * (E - c * D)| := by
    rw [abs_mul, abs_of_pos g.pos]
  rw [e, abs_le]
  rw [abs_le] at i' j'
  constructor
  · linarith [mul_le_mul_of_nonneg_left i'.1 hc.le]
  · linarith [mul_le_mul_of_nonneg_left i'.2 hc.le]

end OAI.NumberTheory.Langlands.FundamentalCurve
