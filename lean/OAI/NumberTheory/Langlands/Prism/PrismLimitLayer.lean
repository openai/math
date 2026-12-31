module

public import OAI.NumberTheory.Langlands.Prism.PrismLayer
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.Score.PairLayer
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Passing layer formulas to rescaled limits
-/

public section

namespace OAI.NumberTheory.Langlands.Prism

open MeasureTheory Filter Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  (R : Prism L o) {F G : Score L}

lemma fee_layer_bound {b : ℝ} (hb : 0 ≤ b) {z : X} (hz : shift o (-b) ≤ z) (u : L) (x : ℝ) :
    |R.fee z (-b) b u - if x ≤ 0 then R.fee z (-b) b ⊤ else 0| ≤
      b * |rk u - if x ≤ 0 then rk (⊤ : L) else 0| := by
  have h : -b ≤ b := by linarith
  split
  · obtain ⟨p,q⟩ := R.fee_mono_bounds z h (le_top (a := u))
    rw [abs_of_nonpos (sub_nonpos.mpr (rk_mono (le_top (a := u)))), abs_le]
    constructor <;> linarith
  · obtain ⟨p,q⟩ := R.fee_mono_bounds z h (bot_le (a := u))
    rw [fee_bot _ hz, rk_bot] at p q
    rw [abs_of_nonneg (sub_nonneg.mpr (rk_nonneg u)), abs_le]
    constructor <;> linarith

variable [MetricSpace X] [BTMetric X] [CompleteSpace X]

/-- For scalar-bounded-after-rescaling test points, if their normalized J has the
right limit against indicators then also against any flag. -/
theorem tendsto_ratio_pair_of_ind {M : ℝ} (hM : 0 ≤ M) {z : ℝ → X}
    (hb : ∀ s, 0 < s → z s ∈ Set.Icc (shift o (-(s*M))) (shift o (s*M)))
    (hp : ∀ u : L, Tendsto (fun s => R.J (.ind u) (z s) / s)
      atTop (𝓝 ((Score.ind u).pair G)))
    (hf : F.L2) (hg : G.L2) :
    Tendsto (fun s => R.J F (z s) / s) atTop (𝓝 (F.pair G)) := by
  have := BTMetric.rankCC X
  let q s := R.fee (z s) (-(s*M)) (s*M)
  let f s (t : ℝ) := (q s (F.ge t) - if t ≤ 0 then q s ⊤ else 0) / s
  have m (s : ℝ) (hs : 0 < s) : -(s*M) ≤ s*M := neg_le_self (mul_nonneg hs.le hM)
  have i (s : ℝ) (hs : 0 < s) : Integrable (f s) ∧ R.J F (z s) / s = ∫ t, f s t := by
    obtain ⟨h,k⟩ := (R.hasRay hf).by_layer hf.l1 (m s hs) (hb s hs).1 (hb s hs).2
    refine ⟨h.div_const s, ?_⟩
    rw [k, ← integral_div]
  have lim (u : L) : Tendsto (fun s => q s u / s) atTop (𝓝 (G.pair (.ind u))) := by
    rw [Score.pair_comm]
    refine (hp u).congr' ((eventually_gt_atTop 0).mono fun s hs => ?_)
    dsimp
    rw [R.J_ind (m s hs) (hb s hs).1 (hb s hs).2]
  rw [Score.pair_comm, (hg.pair_by_layer hf).2]
  refine Tendsto.congr' ((eventually_gt_atTop 0).mono fun s hs => (i s hs).2.symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence _
    ((eventually_gt_atTop 0).mono fun s hs => (i s hs).1.aestronglyMeasurable) ?_
    ((Score.mean_by_layer hf.l1).1.abs.const_mul M) (.of_forall fun t => ?_)
  · filter_upwards [eventually_gt_atTop 0] with s hs
    refine .of_forall fun t => ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs, div_le_iff₀ hs, mul_comm _ s, ← mul_assoc]
    exact R.fee_layer_bound (mul_nonneg hs.le hM) (hb s hs).1 _ _
  · simp only [f, Score.pairLayer, sub_div]
    split
    · apply (lim _).sub
      simpa using lim ⊤
    · simpa using lim (F.ge t)

end OAI.NumberTheory.Langlands.Prism
