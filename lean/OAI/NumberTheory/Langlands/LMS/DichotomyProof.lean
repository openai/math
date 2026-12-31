module

public import OAI.NumberTheory.Langlands.LMS.DichotomyAPI
public import OAI.NumberTheory.Langlands.LMS.RevalueAPI
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Call
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.LinearCombination

/-!
# Purity dichotomy proof

If not pure, the system splits as a nontrivial average in the sense
of HalfSplit. We use the mixed metric cross form against a bounded
observable to partition each rank. Cross is modular in each variable:
sorting preserves midpoint; cross is affine along geodesics. Also
it is supermodular in the two variables by ordering contraction.
Thus normalized increments against ordered cuts are valuations.
Bounded domination gives integrability. Use revaluation theory.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS
open _root_.MeasureTheory _root_.Filter Topology

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {A B : Row C}

namespace DichotomyProof

open Geometry.Langlands Probability.Langlands

/-! ### HalfSplit from rank splitting -/

section
variable {S T U : LMS C} (f : S.Hom T) (g : S.Hom U)
  (hr : ∀ {A} (x : S A), rk x = (rk (f x) + rk (g x)) / 2)
include hr

private theorem gap_eq (x y : S A) :
    gap x y = (gap (f x) (f y) + gap (g x) (g y)) / 2 := by
  unfold gap
  rw [hr x, hr (x ⊓ y), f.map_inf, g.map_inf]
  ring


private theorem disp (x y : S A) :
    displacement x y =
      ((2 : ENNReal)⁻¹) • (displacement (f x) (f y) + displacement (g x) (g y)) := by
  have hn : ((2 : ENNReal)⁻¹) ≠ ⊤ := by simp
  have i := integrable_displacement (f x) (f y)
  have j := integrable_displacement (g x) (g y)
  have : IsFiniteMeasure (((2 : ENNReal)⁻¹) •
      (displacement (f x) (f y) + displacement (g x) (g y))) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hn.lt_top (measure_lt_top ..)
  apply displacement_eq _ _ ((i.add_measure j).smul_measure hn)
  intro s
  rw [callPayoff_smul_measure, callPayoff_add_measure i j, callPayoff_displacement,
    callPayoff_displacement, gap_eq f g hr y, f.map_shift, g.map_shift,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private theorem dist_sq (x y : S A) :
    dist x y ^ 2 = (dist (f x) (f y) ^ 2 + dist (g x) (g y) ^ 2) / 2 := by
  have i : Integrable (fun t => t ^ 2) (displacement (f x) (f y)) :=
    (memLp_displacement ..).integrable_sq
  have j : Integrable (fun t => t ^ 2) (displacement (g x) (g y)) :=
    (memLp_displacement ..).integrable_sq
  simp only [BTMetric.dist_eq_d₂, ← integral_sq_displacement]
  rw [disp f g hr, integral_smul_measure, integral_add_measure i j,
    smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private theorem cont (A) : Continuous (fun x : S A => f x) := by
  refine LipschitzWith.continuous (K := 2) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [NNReal.coe_ofNat]
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  linear_combination
    -2 * dist_sq f g hr x y + sq_nonneg (dist (g x) (g y)) + 2 * sq_nonneg (dist x y)

private theorem split (x : S A) (hne : rk (f x) ≠ rk (g x)) : Nonempty (HalfSplit S) :=
  ⟨⟨T, U, f, g, hr, disp f g hr, dist_sq f g hr, cont f g hr,
    cont g f (fun z => by rw [hr z, add_comm]), A, x, hne⟩⟩
end

/-! ### Cross increments -/

section
variable (S : LMS C)

private theorem modular (x x' : S A) (y : S B) :
    S.cross (x ⊔ x') y + S.cross (x ⊓ x') y = S.cross x y + S.cross x' y := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 : ℝ) / 2 ≤ 1 := by norm_num
  have h := S.cross_interp_left (x ⊔ x') (x ⊓ x') y h0 h1
  rw [interp_sup_inf, S.cross_interp_left _ _ _ h0 h1] at h
  linear_combination -2 * h

private theorem increasing {x x' : S A} {y y' : S B} (hx : x ≤ x') (hy : y ≤ y') :
    S.cross x y' - S.cross x y ≤ S.cross x' y' - S.cross x' y := by
  have h₁ : S.mul x y' ≤ S.mul x' y' := S.mul_mono hx le_rfl
  have h₂ : S.mul x y ≤ S.mul x y' := S.mul_mono le_rfl hy
  have h := BTMetric.dist_sup_add_dist_inf (S.mul x' y') (S.mul x y') (S.mul x y) (S.mul x y')
  rw [sup_eq_left.mpr h₁, sup_eq_right.mpr h₂, inf_eq_right.mpr h₁,
    inf_eq_left.mpr h₂, S.dist_mul_left, S.dist_mul_right, dist_self,
    S.dist_mul_sq] at h
  linear_combination h / 2

private def inc (y y' : S B) (k : ℝ) (x : S A) : ℝ :=
  (S.cross x y' - S.cross x y) / k

variable {y y' : S B} {k : ℝ}

private theorem mono (hy : y ≤ y') (hk : 0 < k) (A) :
    Monotone (inc S y y' k : S A → ℝ) := fun _ _ hx =>
  div_le_div_of_nonneg_right (increasing S hx hy) hk.le

/-! ### Domination by twice-rank gives integrability -/

private theorem int (v w : S A → ℝ) (hv : Monotone v) (hw : Monotone w)
    (h : ∀ x, v x + w x = 2 * rk x) (x z : S A) :
    IntegrableOn (fun r => v z - v (z ⊓ shift x r)) (Set.Ici 0) := by
  have hm : Antitone (fun r => v z - v (z ⊓ shift x r)) := fun _ _ hr =>
    sub_le_sub le_rfl (hv (inf_le_inf le_rfl (shift_mono_right _ hr)))
  refine ((BT.integrable_gap x z).integrable.const_mul 2).mono'
    hm.measurable.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  have he : z ⊓ shift x r ≤ z := inf_le_left
  change ‖v z - v (z ⊓ shift x r)‖ ≤ 2 * gap z (shift x r)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (hv he)), gap]
  linear_combination h z - h (z ⊓ shift x r) + hw he

/-! ### Revalue against one increment and its remainder -/

private theorem exists_hom [RevalueAPI.{u}] (hy : y ≤ y') (hk : 0 < k)
    (hr : rk y' - rk y = k) {z z' : S B} (hz : z ≤ z')
    (h : ∀ {A} (x : S A), inc S y y' k x + inc S z z' k x = 2 * rk x) :
    ∃ T : LMS C, ∃ f : S.Hom T, ∀ {A} (x : S A), rk (f x) = inc S y y' k x := by
  refine (RevalueAPI.exists_hom S (inc S y y' k)
    (fun hx => mono S hy hk _ hx) ?_ ?_ ?_ ?_ ?_ ?_ ?_).imp
      (fun T => Exists.imp fun _ hf => hf.1)
  · intro A x x'
    unfold inc
    linear_combination (modular S x x' y' - modular S x x' y) / k
  · intro A
    rw [inc, S.cross_zero_left, S.cross_zero_left, sub_self, zero_div]
  · intro A x r
    rw [inc, inc, S.cross_shift_left, S.cross_shift_left]
    linear_combination r * hr / k + r * (div_self hk.ne')
  · intro A D e x
    rw [inc, inc, S.cross_act_left, S.cross_act_left]
  · intro A D hh x u
    unfold inc
    linear_combination (S.cross_sum_left hh x u y' - S.cross_sum_left hh x u y) / k
  · intro A D x u
    rw [inc, inc, inc, S.cross_mul_left, S.cross_mul_left]
    ring
  · intro A
    exact int S _ _ (mono S hy hk A) (mono S hz hk A) h

/-! ### Detection of impurities -/

private theorem detect [RevalueAPI.{u}] (x : S A) (hx : rk x = 0)
    (y : S B) (hy : rk y = 0) (hb : IsScalarBound 0 y) (hne : S.cross x y ≠ 0) :
    Nonempty (HalfSplit S) := by
  obtain ⟨r, lr, ur⟩ := hb
  let k := max r 1
  have rk' : r ≤ k := le_max_left ..
  have hk : 0 < k := zero_lt_one.trans_le (le_max_right ..)
  let l : S B := shift 0 (-k)
  let u : S B := shift 0 k
  have hl : l ≤ y := (shift_mono_right _ (neg_le_neg rk')).trans lr
  have hu : y ≤ u := ur.trans (shift_mono_right _ rk')
  have el : rk y - rk l = k := by
    simp [hy, l, rk_shift, S.mass, S.rk_zero]
  have eu : rk u - rk y = k := by
    simp [hy, u, rk_shift, S.mass, S.rk_zero]
  have sum : ∀ {D} (w : S D), inc S l y k w + inc S y u k w = 2 * rk w := by
    intro D w
    unfold inc l u
    rw [S.cross_shift_right, S.cross_shift_right, ← add_div, div_eq_iff hk.ne']
    ring
  obtain ⟨T, f, hf⟩ := exists_hom S hl hk el hu sum
  obtain ⟨U, g, hg⟩ := exists_hom S hu hk eu hl (fun w => (add_comm ..).trans (sum w))
  refine split f g (fun w => ?_) x ?_
  · rw [hf, hg, sum]
    ring
  · intro e
    rw [hf, hg] at e
    unfold inc l u at e
    rw [S.cross_shift_right, S.cross_shift_right, S.cross_zero_right, hx,
      div_left_inj' hk.ne'] at e
    apply hne
    linear_combination e / 2

private theorem pure [RevalueAPI.{u}] (h : ¬ Nonempty (HalfSplit S)) : S.Pure where
  centered {A} x hx := by
    rw [S.centered_iff]
    suffices ∀ y : S A, S.cross x y = 0 by exact this x
    refine (dense_isScalarBound 0).induction ?_ ?_
    · intro y hy
      by_contra e
      apply h
      change IsScalarBound 0 y at hy
      refine detect S x hx (shift y (-rk y)) ?_ (hy.shift _) ?_
      · rw [rk_shift, S.mass, one_mul, add_neg_cancel]
      · rw [S.cross_shift_right, hx, mul_zero, add_zero]
        exact e
    · exact isClosed_eq ((S.continuous_cross A A).comp
        (continuous_const.prodMk continuous_id)) continuous_const
end
end DichotomyProof

public theorem dichotomyAPI_of_revalue [RevalueAPI.{u}] : DichotomyAPI.{u} where
  dichotomy S := or_iff_not_imp_right.mpr (DichotomyProof.pure S)

end OAI.NumberTheory.Langlands.LMS
