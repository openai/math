module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Limits of readings
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Plate

open MeasureTheory Filter Topology

universe u v

variable {X : Type u} [Lattice X] [Ranked X]
variable {E : Type v}

@[expose] def Shifts.auto (S : Shifts X) (r : ℝ) : X ≃o X where
  toFun x := S.move x r
  invFun x := S.move x (-r)
  left_inv x := by simp only [S.add, add_neg_cancel, S.zero]
  right_inv x := by simp only [S.add, neg_add_cancel, S.zero]
  map_rel_iff' := by
    intro x y
    change S.move x r ≤ S.move y r ↔ _
    refine ⟨fun h => ?_, fun h => S.mono h le_rfl⟩
    simpa only [S.add, add_neg_cancel, S.zero] using S.mono h (le_refl (-r))

theorem Shifts.gap_move (S : Shifts X) (x y : X) (r : ℝ) :
    gap (S.move x r) (S.move y r) = gap x y := by
  have m : S.move (x ⊓ y) r = S.move x r ⊓ S.move y r := map_inf (S.auto r) x y
  rw [gap, ← m, S.rk_move, S.rk_move, add_sub_add_right_eq_sub, gap]

private theorem gap_bias (u v x y : X) :
    gap u v - gap x y ≤ rdist u x + rdist v y := by
  rw [rdist_comm v y]
  linarith [gap_triangle u x v, gap_triangle x y v, gap_le_rdist u x, gap_le_rdist y v]

theorem Shifts.limit_gap (S : Shifts X) {u v : ℕ → X} {x y : X}
    (hu : Tendsto (fun n => rdist (u n) x) atTop (𝓝 0))
    (hv : Tendsto (fun n => rdist (v n) y) atTop (𝓝 0)) (r : ℝ) :
    Tendsto (fun n => gap (S.move (u n) r) (v n)) atTop (𝓝 (gap (S.move x r) y)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have sum := hu.add hv
  rw [add_zero] at sum
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) sum
  have e : rdist (S.move (u n) r) (S.move x r) = rdist (u n) x := by
    simp only [rdist, S.gap_move]
  rw [Real.dist_eq, abs_sub_le_iff, ← e]
  refine ⟨gap_bias .., ?_⟩
  rw [rdist_comm, rdist_comm (v n)]
  exact gap_bias ..

variable {μ : Measure (E → ℝ)} {p q : ℕ → Word E} {f g : (E → ℝ) → ℝ}

/-- AE bounded convergence of words implies convergence of square error. -/
theorem Approx.error [IsFiniteMeasure μ] (a : Approx μ p f) :
    Tendsto (fun n => ∫ z, ((p n).read z - f z) ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := a.bound
  obtain ⟨s, hs⟩ := a.var.2
  rw [← show ∫ _, (0 : ℝ) ∂μ = 0 by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (r + s) ^ 2)
    (.of_forall fun n => (((p n).measurable.sub a.var.1).pow_const 2).aestronglyMeasurable)
    (.of_forall fun n => ?_) (integrable_const _) ?_
  · filter_upwards [hr n, hs] with z u v
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub ..).trans (add_le_add u v)) _
  · filter_upwards [a.lim] with z h
    simpa using (h.sub_const (f z)).pow 2

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Shifts X} {F : E → X}

theorem Model.limit_gap (M : Model S F μ)
    (a : Approx μ p f) (b : Approx μ q g) (s : ℝ)
    {I : Type*} {l : Filter I} [l.IsCountablyGenerated] {u v : I → ℕ}
    (hu : Tendsto u l atTop) (hv : Tendsto v l atTop) :
    Tendsto (fun i => gap (S.move ((q (v i)).eval S F) (-s)) ((p (u i)).eval S F)) l
      (𝓝 (∫ z, max (g z - f z - s) 0 ∂μ)) := by
  simp_rw [M.calls]
  have := M.prob
  obtain ⟨c, hc⟩ := a.bound
  obtain ⟨d, hd⟩ := b.bound
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => max (d + c - s) 0)
    (.of_forall fun i => ?_) (.of_forall fun i => ?_) (integrable_const _) ?_
  · exact ((((q _).measurable.sub (p _).measurable).sub_const _).max
      measurable_const).aestronglyMeasurable
  · filter_upwards [hc (u i), hd (v i)] with z r t
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right ..)]
    refine max_le_max (sub_le_sub_right ?_ _) le_rfl
    rw [sub_eq_add_neg]
    exact add_le_add ((le_abs_self _).trans t) ((neg_le_abs _).trans r)
  · filter_upwards [a.lim, b.lim] with z r t
    exact (((t.comp hv).sub (r.comp hu)).sub_const s).max tendsto_const_nhds

end OAI.NumberTheory.Langlands.FundamentalCurve.Plate
