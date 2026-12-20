module
public import OAI.NumberTheory.RankCircuits.Pas.Recurrence.Basic
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Analysis.Complex.Circle

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas.Roll
open Real Filter
open scoped Topology

/-- Returns to `i` with rising j. -/
def returns (θ : ℝ) (i : ℤ) : Filter ℤ :=
  atTop ⊓ comap (fun j : ℤ => Circle.exp (j*θ)) (𝓝 (Circle.exp (i*θ)))

lemma returns_atTop (θ : ℝ) (i : ℤ) : returns θ i ≤ atTop := inf_le_left

instance (θ : ℝ) (i : ℤ) : NeBot (returns θ i) := by
  simp only [returns, ← zsmul_eq_mul, Circle.exp_zsmul]
  rw [neBot_inf_comap_iff_map, inf_comm]
  exact mapClusterPt_atTop_zpow_iff_pow.mpr (mapClusterPt_self_zpow_atTop_pow ..)

/-- Error bound independent of metric model. -/
def wobble (θ C x : ℝ) (i j : ℤ) : ℝ :=
  C * (|va θ (j*θ)*x - va θ (i*θ)*x| + |vb θ (j*θ)*x - vb θ (i*θ)*x|)

lemma tendsto_wobble (θ C x : ℝ) (i : ℤ) :
    Tendsto (wobble θ C x i) (returns θ i) (𝓝 0) := by
  have h : Tendsto (fun j : ℤ => Circle.exp (j*θ) : ℤ → Circle)
      (returns θ i) (𝓝 (Circle.exp (i*θ))) := map_le_iff_le_comap.mpr inf_le_right
  have h' : Tendsto (fun j : ℤ => (Circle.exp (j*θ) : ℂ)) (returns θ i)
      (𝓝 (Circle.exp (i*θ) : ℂ)) := continuous_subtype_val.continuousAt.tendsto.comp h
  have hc : Tendsto (fun j : ℤ => cos (j*θ)) (returns θ i) (𝓝 (cos (i*θ))) := by
    simpa only [Function.comp_def, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using
      Complex.continuous_re.continuousAt.tendsto.comp h'
  have hs : Tendsto (fun j : ℤ => sin (j*θ)) (returns θ i) (𝓝 (sin (i*θ))) := by
    simpa only [Function.comp_def, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using
      Complex.continuous_im.continuousAt.tendsto.comp h'
  have hb := hs.div_const (sin θ)
  have ha := hc.sub (hb.const_mul (cos θ))
  suffices Tendsto (wobble θ C x i) (returns θ i) (𝓝 (wobble θ C x i i)) by
    simpa [wobble] using this
  exact ((((ha.mul_const _).sub_const _).abs).add (((hb.mul_const _).sub_const _).abs)).const_mul _

variable {X : Type*} [MetricSpace X] {o : X} {M : ℤ → ℝ → X → X} {θ C : ℝ}
  (h : Roll o M θ C)

include h

lemma le_wobble
    (hM : ∀ j x, M j x o = M (j+1) (2 * cos θ * x) (M (j+2) (-x) o))
    (i j : ℤ) (x : ℝ) : dist (M j x o) (M i x o) ≤ wobble θ C x i j := by
  rw [h.formula_all hM, h.formula_all hM]
  exact h.beam_speed ..

lemma returns_zero (x : ℝ) :
    Tendsto (fun j => M j x o) (returns θ 0) (𝓝 (M 0 x o)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (tendsto_wobble θ C x 0)
  filter_upwards [eventually_ge_atTop (0:ℤ) |>.filter_mono (returns_atTop θ 0)] with j hj
  rw [h.formula_nn j hj, h.formula_nn 0 le_rfl]
  exact h.beam_speed ..

/-- Sparsity return. -/
theorem zero_le (x : ℝ) (y : X) (B : ℝ) (hpos : ∀ j : ℤ, 0 < j → dist (M j x o) y ≤ B) :
    dist (M 0 x o) y ≤ B := by
  apply le_of_tendsto ((h.returns_zero x).dist tendsto_const_nhds)
  exact (eventually_gt_atTop (0:ℤ) |>.filter_mono (returns_atTop θ 0)).mono hpos

end OAI.NumberTheory.RankCircuits.Pas.Roll
