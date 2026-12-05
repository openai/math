module

public import OAI.Yamabe.Sobolev.ConeSymbol
public import OAI.Yamabe.Sobolev.Eval
import OAI.Yamabe.Sobolev.ModeDerivatives
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace OAI

open Filter Set MeasureTheory
open scoped Topology Real ContDiff

noncomputable section
namespace Yamabe.Sobolev.Cone
open Manifolds

variable {ι : Type*} [Fintype ι]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : (ι → ℝ) → E →L[ℝ] F} {w : ℝ → ℝ}
  {s t : ℝ}

private lemma KernelConditions.exists_diag (h : KernelConditions k w) (hst : t ≤ s+1) (a : ℝ) :
    ∃ A : Modes ι E s →L[ℝ] Modes ι F t,
      ∀ u n, (A u).coef n = symbol k w n a (u.coef n) := by
  obtain ⟨C, hC, hb⟩ := h.estimate
  have hbound (u : Modes ι E s) (n : ι → ℤ) :
      frequencyWeight t n * ‖symbol k w n a (u.coef n)‖ ≤ C * (frequencyWeight s n * ‖u.coef n‖) := by
    refine (mul_le_mul (frequencyWeight_mono hst _) ((symbol k w n a).le_opNorm _) (norm_nonneg _)
      (frequencyWeight_pos ..).le).trans ?_
    rw [frequencyWeight_add, frequencyWeight_one, mul_assoc, ← mul_assoc (1 + ‖n‖), mul_left_comm]
    exact mul_le_mul_of_nonneg_right (hb n a) (mul_nonneg (frequencyWeight_pos ..).le (norm_nonneg _))
  let A : Modes ι E s →ₗ[ℝ] Modes ι F t :=
    { toFun := fun u => ⟨_, u.mem.of_le C (hbound u)⟩
      map_add' := fun _ _ => Modes.ext (funext fun n => map_add (symbol k w n a) _ _)
      map_smul' := fun _ _ => Modes.ext (funext fun n => map_smul (symbol k w n a) _ _) }
  exact ⟨A.mkContinuous C (fun u => Modes.norm_le_of_weighted_coef_le _ _ hC (hbound u)),
    fun _ _ => rfl⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private lemma eval_sum (u : Modes ι E s) (hs : (Fintype.card ι : ℝ)/2 < s) (x : UnitAddTorus ι) :
    HasSum (fun n => cas n x • u.coef n) (u.eval x) :=
  (((u.summable_norm_coef hs).mul_left 2).of_norm_bounded (fun n => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (abs_cas_le ..) (norm_nonneg _))).hasSum

private lemma KernelConditions.average (h : KernelConditions k w)
    (hs : (Fintype.card ι : ℝ)/2 < s) (hst : t = s+1) :
    ∃ A : Modes ι E s →L[ℝ] Modes ι F t,
      ∀ u x, (A u).eval x = ∫ z, carrier k w z (u.eval (shift x z)) ∂measure ι := by
  have ht : (Fintype.card ι : ℝ)/2 < t := by linarith
  obtain ⟨C, hc⟩ := h.exists_diag hst.le 0
  obtain ⟨S, hS⟩ := h.exists_diag hst.le (-(π/2))
  refine ⟨C + Modes.reflFreq.toContinuousLinearEquiv.toContinuousLinearMap.comp S, fun u x => ?_⟩
  change (C u + Modes.reflFreq (S u)).eval x = _
  rw [Modes.eval_add ht]
  exact h.synthesis x (u.summable_norm_coef hs) (eval_sum u hs)
    ((eval_sum (C u) ht x).congr_fun (by simp [hc]))
    ((eval_sum (Modes.reflFreq (S u)) ht x).congr_fun (by simp [hS]))

private lemma exists_bump (L : (ι → ℝ) →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ η : (ι → ℝ) → ℝ, Bump η ∧ ∀ v, η v ≠ 0 → ‖v‖ < r ∧ 0 ≤ L v := by
  have : ∃ w, ∀ᶠ v in 𝓝 w, ‖v‖ < r ∧ 0 ≤ L v := by
    by_cases h : ∃ w, ‖w‖ < r ∧ 0 < L w
    · obtain ⟨w, hw, hw'⟩ := h
      exact ⟨w, (continuous_norm.continuousAt.eventually (gt_mem_nhds hw)).and
        (L.continuous.continuousAt.eventually (le_mem_nhds hw'))⟩
    · push Not at h
      refine ⟨0, ?_⟩
      filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖(0 : ι → ℝ)‖ < r by simpa))] with v hv
      exact ⟨hv, by simpa using h (-v) (by rw [norm_neg]; exact hv)⟩
  obtain ⟨w, hw⟩ := this
  obtain ⟨d, hd, hdw⟩ := Metric.mem_nhds_iff.mp hw
  let b : ContDiffBump w := ⟨d/2, d, by positivity, by linarith⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed, b.integral_normed⟩,
    fun v hv => hdw ?_⟩
  change v ∈ Function.support (b.normed volume) at hv
  rw [b.support_normed_eq] at hv
  exact hv

/-- Local order -1 parametrix on a halfspace, including possibly degenerate (full-space) case. -/
public lemma parametrix (L : (ι → ℝ) →L[ℝ] ℝ) (K : F →L[ℝ] (ι → ℝ) →L[ℝ] E)
    (hs : (Fintype.card ι : ℝ)/2 < s) (hst : t = s+1)
    {x : ι → ℝ} {U : Set (ι → ℝ)} (hU : U ∈ 𝓝[{y | 0 ≤ L y}] x) :
    ∃ A : Modes ι E s × Modes ι F s →L[ℝ] Modes ι E t,
      ∀ᶠ y in 𝓝[{y | 0 ≤ L y}] x, ∀ u : Modes ι E s, ∀ g : Modes ι F s,
        (∀ z ∈ U, HasFDerivAt (u.eval ∘ torusQuotient) (K (g.eval (torusQuotient z))) z) →
        (A (u, g)).eval (torusQuotient y) = u.eval (torusQuotient y) := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
  obtain ⟨η, h, hb⟩ := exists_bump L (half_pos hr)
  obtain ⟨B, hB⟩ := (h.val E).average hs hst
  obtain ⟨C, hC⟩ := (h.grad K.flip).average hs hst
  refine ⟨B.coprod C, Metric.mem_nhdsWithin_iff.mpr ⟨_, half_pos hr, ?_⟩⟩
  rintro y ⟨hy, hy'⟩ u g hd
  change (B u + C g).eval _ = _
  rw [Modes.eval_add (by linarith), Pi.add_apply, hB, hC, add_comm]
  refine h.recover K.flip _ (u.continuous_eval hs) (g.continuous_eval hs) ?_
  intro v hv a ha
  have ha0 := ha.1
  have hz : y + a • v ∈ U := hsub (by
    constructor
    · rw [Metric.mem_ball] at hy ⊢
      refine (dist_triangle _ y _).trans_lt ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha0]
      linarith only [hy, (hb v hv).1, mul_le_of_le_one_left (norm_nonneg v) ha.2]
    · rw [Set.mem_ofPred_eq, map_add, map_smul]
      exact add_nonneg hy' (smul_nonneg ha0 (hb v hv).2))
  simp only [shift, ← torusQuotient_add, ContinuousLinearMap.flip_apply]
  have hline : HasDerivAt (fun a : ℝ => y + a • v) v a := by
    simpa using ((hasDerivAt_id' a).smul_const v).const_add y
  exact (hd _ hz).comp_hasDerivAt a hline

end Yamabe.Sobolev.Cone

end

end OAI
