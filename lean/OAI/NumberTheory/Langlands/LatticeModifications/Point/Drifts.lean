module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Frost
import OAI.NumberTheory.Langlands.LatticeModifications.RatesSnow
import OAI.NumberTheory.Langlands.CubeChart.Cube

/-!
# Cubic-scale calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point
namespace Drifts

open Filter _root_.Topology Real Speed

lemma gap (c x y : ℝ) (hx : 0 < x) (hy : x < y) :
    ∀ᶠ m in comap Micro.M atTop, c + 2 * m.lg ^ x ≤ m.lg ^ y := by
  have lim : Tendsto Micro.lg (comap Micro.M atTop) atTop :=
    Real.tendsto_log_atTop.comp tendsto_comap
  filter_upwards [((tendsto_rpow_atTop hx).comp lim).eventually (eventually_ge_atTop c),
    ((tendsto_rpow_atTop (sub_pos.mpr hy)).comp lim).eventually (eventually_ge_atTop 3)]
    with m (h : c ≤ m.lg ^ x) (h' : 3 ≤ m.lg ^ (y-x))
  rw [Real.rpow_sub m.lg_pos, le_div_iff₀ (by positivity)] at h'
  linarith

lemma cold_coarser {c} (hc : 0 < c) :
    ∀ᶠ m in comap Micro.M atTop, 40*m.coldSide ≤ c*m.rowScale false := by
  filter_upwards [gap (log 40 - log c + log 2) (6:ℕ) 6.15 (by norm_num) (by norm_num)] with m h
  rw [Real.rpow_natCast] at h
  change 40 * exp _ ≤ c * (dyad _ / exp _)
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity), log_mul hc.ne' (by positivity),
    log_div (by positivity) (by positivity), log_exp, log_exp]
  have hl : 1 ≤ m.lg := by rw [Micro.lg, ← exp_le_exp,exp_log m.M_pos]; exact m.gt.le
  linarith [lt_log_dyad (-(m.lg^6)), pow_le_pow_right₀ hl (by decide : 3 ≤ 6)]

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

/-- Multiplying points in small cubes of side a·r, b·r (a,b∈[0,50])
lands within side (a+b+0.1)·r, and similarly for inversion. -/
structure Step (r : ℝ) : Prop where
  pos : 0 < r
  mul {a b} : a ∈ Set.Icc (0:ℝ) 50 → b ∈ Set.Icc (0:ℝ) 50 →
    ∀ {x}, x ∈ S.chart.cube (a*r) →
    ∀ {y}, y ∈ S.chart.cube (b*r) →
      x*y ∈ S.chart.cube ((a+b+0.1)*r)
  inv {a} : a ∈ Set.Icc (0:ℝ) 50 →
    ∀ {x}, x ∈ S.chart.cube (a*r) →
      x⁻¹ ∈ S.chart.cube ((a+0.1)*r)

open scoped Pointwise in
lemma step (h : S.chart.Local) : ∀ᶠ r in 𝓝[>] (0:ℝ), Step S r := by
  obtain ⟨B,hB,m⟩ := h.mul_cube
  obtain ⟨C,hC,i⟩ := h.inv_cube
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp m
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hU hV) i)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity :
    (0:ℝ) < d/50)), mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity :
    (0:ℝ) < 0.1 / ((max B C)*50*50)))] with r (hr : 0 < r) (rd : r < _) (rc : r < _)
  have ball {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 50) : a*r ∈ Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ha.1 hr.le)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha.2 hr.le) (by linarith)
  have small {a b e : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 50) (hb : b ∈ Set.Icc (0:ℝ) 50)
      (he : e ≤ max B C) : e*(a*r)*(b*r) ≤ 0.1*r := by
    rw [lt_div_iff₀' (by positivity)] at rc
    obtain ⟨ha,ha'⟩ := ha
    obtain ⟨hb,hb'⟩ := hb
    calc
      _ ≤ (max B C)*(50*r)*(50*r) := by gcongr
      _ = (max B C*50*50*r)*r := by ring
      _ ≤ _ := by gcongr
  refine ⟨hr, ?_, ?_⟩

  · intro a b ha hb x hx y hy
    refine S.chart.cube_mono ?_ (@hUV (a*r,b*r)
      ⟨(sub (ball ha)).1.1,(sub (ball hb)).1.2⟩ _ (Set.mul_mem_mul hx hy))
    linarith [small ha hb (le_max_left _ _)]
  · intro a ha x hx
    refine S.chart.cube_mono ?_ ((sub (ball ha)).2 (by simpa using hx))
    linarith [small ha ha (le_max_right _ _)]

lemma step_cold (h : S.chart.Local) :
    ∀ᶠ m in comap Micro.M atTop, Step S m.coldSide :=
  Micro.coldSide_lim.eventually (step S h)

lemma funnel {c : ℝ} (hc : 0 < c) (h : S.chart.Local) :
    ∀ᶠ m in comap Micro.M atTop,
      ∀ {x}, x ∈ S.chart.cube (20*m.coldSide) →
      ∀ {y}, y ∈ S.chart.cube m.coldSide →
        x⁻¹*y ∈ S.chart.cube (c*m.rowScale false) := by
  filter_upwards [step_cold S h,cold_coarser hc] with m s coarse x hx y hy
  have hy' : y ∈ S.chart.cube (1*m.coldSide) := by simpa using hy
  refine S.chart.cube_mono ?_ (s.mul (by norm_num) (by norm_num)
    (s.inv (by norm_num) hx) hy')
  linarith [s.pos]

end Drifts
end OAI.NumberTheory.Langlands.LatticeModifications.Point
