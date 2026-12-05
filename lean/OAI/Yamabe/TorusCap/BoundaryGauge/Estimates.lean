module
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous

namespace OAI

/-!
# Two absorption estimates

Elementary integral bounds used in slice uniqueness (`absorb`) and small-flat
rigidity (`rigid`).
-/

public section
noncomputable section
namespace Yamabe.TorusCap.BoundaryGauge

open MeasureTheory
open scoped RealInnerProductSpace

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

omit [μ.IsOpenPosMeasure] in
private theorem integrable {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace f)

private theorem vanish {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h0 : 0 ≤ f) {c d : ℝ} (hlt : d < c)
    (hint : c * ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ)
    (hpt : ∀ x, g x ≤ d * f x) : ∀ x, f x = 0 := by
  have fi := integrable μ hf
  have hle : c * ∫ x, f x ∂μ ≤ d * ∫ x, f x ∂μ := by
    refine hint.trans ?_
    rw [← integral_const_mul]
    exact integral_mono (integrable μ hg) (fi.const_mul _) hpt
  have hv : ∫ x, f x ∂μ = 0 := by
    rcases (integral_nonneg (μ := μ) h0).eq_or_lt with h|h
    · exact h.symm
    · exact (hle.not_gt (mul_lt_mul_of_pos_right hlt h)).elim
  exact congrFun (Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg h0 fi).mp hv) hf continuous_const)

section Absorb

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type} [Fintype ι]

theorem choose_small (f : ℝ → ℝ) (hf : Continuous f) {a : ℝ} (ha : f 0 < a) :
    ∃ δ > 0, f δ < a :=
  ((frequently_gt_nhds 0).and_eventually
    ((hf.continuousAt (x := 0)).eventually (gt_mem_nhds ha))).exists

private theorem norm_sum_est (e : E ≃L[ℝ] F) {δ : ℝ} (hδ : 0 < δ)
    (u : ι → E) (l : E) (h : ‖l‖ ≤ δ * ∑ i, ‖u i‖) :
    ‖e l‖ ≤ (‖e.toContinuousLinearMap‖ * δ * ‖e.symm.toContinuousLinearMap‖)
      * ∑ i, ‖e (u i)‖ := by
  rw [mul_assoc, mul_assoc]
  refine (e.toContinuousLinearMap.le_opNorm l).trans
    (mul_le_mul_of_nonneg_left (h.trans ?_) (norm_nonneg _))
  apply mul_le_mul_of_nonneg_left _ hδ.le
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
      e.symm.toContinuousLinearMap.le_opNorm (e (u i))

/-- Pointwise control in E norm plus reverse L² control in F norm. -/
theorem absorb (e : E ≃L[ℝ] F) {C : ℝ} (hC : 0 < C) :
    ∃ δ > 0, ∀ (u : ι → X → E) (l : X → E),
      (∀ i, Continuous (u i)) → Continuous l →
      ((∫ x, ∑ i, ‖e (u i x)‖^2 ∂μ) ≤ C * ∫ x, ‖e (l x)‖^2 ∂μ) →
      (∀ x, ‖l x‖ ≤ δ * ∑ i, ‖u i x‖) →
      ∀ i x, u i x = 0 := by
  let D (δ : ℝ) := ‖e.toContinuousLinearMap‖ * δ * ‖e.symm.toContinuousLinearMap‖
  obtain ⟨δ, hδ, hlt⟩ := choose_small (a := 1)
    (fun δ => C * ((D δ)^2 * Fintype.card ι))
    (by unfold D; fun_prop) (by simp [D])
  refine ⟨δ, hδ, fun u l hu hl hint hpt i x => ?_⟩
  have hv := vanish μ (f := fun x => ∑ i, ‖e (u i x)‖^2) (g := fun x => C * ‖e (l x)‖^2)
    (by fun_prop) (by fun_prop) (fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hlt (by rw [one_mul, integral_const_mul]; exact hint) (by
      intro y
      rw [mul_assoc C]
      apply mul_le_mul_of_nonneg_left _ hC.le
      refine (pow_le_pow_left₀ (norm_nonneg _)
        (norm_sum_est e hδ (u := fun i => u i y) _ (hpt y)) _).trans ?_
      rw [mul_pow, mul_assoc ((D δ)^2), ← Finset.card_univ]
      exact mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg _)) x
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hv i
    (Finset.mem_univ i)
  simpa using this

omit [μ.IsOpenPosMeasure] [NormedSpace ℝ F] in
/-- Sum a Fourier-mode energy inequality. -/
theorem energy_sum {K : Type} {C : ℝ} {u : ι → X → F} {l : X → F}
    (hu : ∀ i, Continuous (u i))
    (U : ι → K → ℝ) (L : K → ℝ)
    (hU : ∀ i, HasSum (fun k => U i k / 2) (∫ x, ‖u i x‖^2 ∂μ))
    (hL : HasSum (fun k => L k / 2) (∫ x, ‖l x‖^2 ∂μ))
    (h : ∀ k, ∑ i, U i k ≤ C * L k) :
    (∫ x, ∑ i, ‖u i x‖^2 ∂μ) ≤ C * ∫ x, ‖l x‖^2 ∂μ := by
  rw [integral_finsetSum _ (f := fun i x => ‖u i x‖^2) (fun i _ => integrable μ ((hu i).norm.pow 2))]
  refine hasSum_le (fun k => ?_) (hasSum_sum fun i _ => hU i) (hL.mul_left C)
  rw [← Finset.sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h k) (by norm_num)

end Absorb

section Rigid

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E →L[ℝ] E →L[ℝ] E)

private theorem diff_bound {a s p n : E} {δ : ℝ}
    (ha : ‖a‖ ≤ δ) (hs : ‖s‖ ≤ δ) (h : a - s = p + n) :
    ⟪-Q a a + Q s s, p - n⟫ ≤ (2 * ‖Q‖ * δ) * (‖p‖^2 + ‖n‖^2) := by
  have : 0 ≤ δ := (norm_nonneg _).trans ha
  refine (real_inner_le_norm ..).trans ?_
  have hd : ‖-Q a a + Q s s‖ ≤ (2 * ‖Q‖ * δ) * ‖p + n‖ := by
    rw [show -Q a a + Q s s = -(Q a (a-s) + Q (a-s) s) by
      rw [map_sub, map_sub, sub_apply]; abel, norm_neg, h]
    refine (norm_add_le ..).trans ((add_le_add (Q.le_opNorm₂ ..) (Q.le_opNorm₂ ..)).trans ?_)
    calc
      _ ≤ ‖Q‖ * δ * ‖p + n‖ + ‖Q‖ * ‖p + n‖ * δ := by gcongr
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans ?_
  rw [mul_assoc (2 * ‖Q‖ * δ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [parallelogram_law_with_norm ℝ p n, sq_nonneg (‖p + n‖ - ‖p - n‖)]

/-- Abstract absorption step in small-flat rigidity. Here a is the deviation,
s its soft part, p,n positive & negative hard parts; b is the Hessian applied to a. -/
theorem rigid {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ (a s p n b : X → E),
      Continuous s → Continuous p → Continuous n → Continuous b →
      (∀ x, ‖a x‖ ≤ δ) → (∀ x, ‖s x‖ ≤ δ) →
      (∀ x, a x - s x = p x + n x) →
      (∀ x, b x = -Q (a x) (a x)) →
      ((∫ x, ⟪Q (s x) (s x), p x - n x⟫ ∂μ) = 0) →
      (c * ∫ x, ‖p x‖^2 ∂μ ≤ ∫ x, ⟪b x, p x⟫ ∂μ) →
      (c * ∫ x, ‖n x‖^2 ∂μ ≤ -(∫ x, ⟪b x, n x⟫ ∂μ)) →
      a = s := by
  obtain ⟨δ, hδ, hlt⟩ := choose_small (fun δ => 2 * ‖Q‖ * δ)
    (by fun_prop) (by simpa using hc)
  refine ⟨δ, hδ, fun a s p n b hs hp hn hb ha hs' h hflat hsoft hpos hneg => ?_⟩
  have hvan : ∀ x, ‖p x‖^2 + ‖n x‖^2 = 0 := by
    refine vanish μ (g := fun x => ⟪b x + Q (s x) (s x), p x - n x⟫)
      (by fun_prop) (by fun_prop) (fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))
      hlt ?_ ?_
    · simp only [inner_add_left]
      rw [integral_add, mul_add, integral_add, hsoft, add_zero]
      · simp only [inner_sub_right]
        rw [integral_sub, sub_eq_add_neg]
        · exact add_le_add hpos hneg
        all_goals exact integrable μ (by fun_prop)
      all_goals exact integrable μ (by fun_prop)
    · intro x
      rw [hflat x]
      exact diff_bound Q (ha x) (hs' x) (h x)
  funext x
  apply sub_eq_zero.mp
  have hv : p x = 0 ∧ n x = 0 := by
    simpa using (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp (hvan x)
  rw [h x, hv.1, hv.2, add_zero]

end Rigid
end Yamabe.TorusCap.BoundaryGauge

end

end

end OAI
