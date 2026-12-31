module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.ChargeCost
public import OAI.NumberTheory.Langlands.Paid
import OAI.NumberTheory.Langlands.FuelBand
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Continuity of energy in charge positions -/

noncomputable section

namespace OAI.NumberTheory.Langlands

open FundamentalCurve.Entangle.Chart
open Filter Topology MeasureTheory
open scoped NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {K : Type} [Fintype K] {p : L → Prop} {d : L → ℝ}
    {s : K → ℝ} (hs : ∀ i, 0 ≤ s i)

include hs

omit [CutOK L] in
private lemma bill_mono (u : K → L) : Monotone (bill u s) :=
  fun _ _ h => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (rk_mono (inf_le_inf h le_rfl)) (hs i)

public lemma IsRaw.billed (h : IsRaw p d) (u : K → L) :
    IsRaw p (d + bill u s) :=
  h.of_le (by simp [h.zero,bill]) (r := bill u s ⊤)
    (fun _ _ => add_le_add le_rfl (bill_mono hs u le_top))

variable (h : Paid p d)

include h

private lemma dom : ∃ g : ℝ → ℝ, Integrable g ∧
    ∀ (u : K → L) t, ‖fuelKernel p (d + bill u s) t‖ ≤ g t := by
  let w : ℝ≥0 := ⟨∑ i, s i, Finset.sum_nonneg fun i _ => hs i⟩
  have v := h.tilt [(w,⊤)]
  refine ⟨_,h.integrable.add v.integrable, fun u t => ?_⟩
  have b := h.billed hs u
  rw [Real.norm_of_nonneg (b.kernel_nonneg _)]
  by_cases ht : t ≤ 0
  · apply le_add_of_le_of_nonneg _ (v.kernel_nonneg _)
    rw [fuelKernel,fuelKernel,ite_eq_left ht,ite_eq_left ht]
    apply sub_le_iff_le_add.mpr
    apply b.profit_le
    intro x hx
    simp only [Pi.add_apply]
    linarith [h.net_le hx t,bill_mono hs u (show x ≤ ⊤ from le_top)]
  apply le_add_of_nonneg_of_le (h.kernel_nonneg _) _
  rw [fuelKernel,fuelKernel,ite_eq_right ht,ite_eq_right ht,sub_zero,sub_zero]
  apply b.profit_le
  intro x hx
  refine le_trans ?_ (v.net_le hx t)
  rw [Pi.add_apply,Pi.add_apply,CutTilt.bonus_cons,CutTilt.bonus_nil,add_zero,inf_top_eq,
    mul_comm (w:ℝ)]
  change _ ≤ d x + rk x * (∑ i, s i) - _
  rw [Finset.mul_sum]
  exact sub_le_sub (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (rk_mono inf_le_left) (hs i))) le_rfl

variable [MetricSpace L] [RankMetric L]

private lemma cont (t : ℝ) :
    Continuous (fun u : K → L => rawProfit p (d + bill u s) t) := by
  let C : ℝ≥0 := ⟨∑ i, s i, Finset.sum_nonneg fun i _ => hs i⟩
  have r (u v : K → L) : rawProfit p (d + bill u s) t - rawProfit p (d + bill v s) t ≤
      C * dist u v := by
    rw [sub_le_iff_le_add']
    apply (h.billed hs u).profit_le
    intro x hx
    have e := (h.billed hs v).net_le hx t
    have b : bill u s x - bill v s x ≤ C * dist u v := by
      rw [show (C : ℝ) = ∑ i, s i from rfl,Finset.sum_mul,bill,bill,← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sub_mul,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (hs i)
      refine ((le_abs_self _).trans (abs_rk_sub_le_rdist _ _)).trans ?_
      refine le_trans ?_ (dist_le_pi_dist u v i)
      rw [dist_eq_rdist]
      linarith [rdist_sup_add_rdist_inf x (u i) x (v i),rdist_self x,
        rdist_nonneg (x ⊔ u i) (x ⊔ v i)]
    rw [Pi.add_apply]
    rw [Pi.add_apply] at e
    linarith
  apply LipschitzWith.continuous (K := C)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨r u v, by rw [dist_comm]; exact r v u⟩

public lemma continuous_billed :
    Continuous (fun u : K → L => (fuel p (d + bill u s)).toReal) := by
  obtain ⟨g,hg,j⟩ := dom hs h
  have e (u) : Paid p (d + bill u s) :=
    (h.billed hs u).paid (hg.mono' (h.billed hs u).measurable_kernel.aestronglyMeasurable
      (ae_of_all _ (j u)))
  change Continuous (fun u => billRaw p (d + bill u s))
  simp_rw [fun u => (e u).bill]
  refine continuous_const.mul (continuous_of_dominated
    (fun u => (e u).integrable.aestronglyMeasurable) (fun u => ae_of_all _ (j u))
    hg (.of_forall fun t => ?_))
  unfold fuelKernel
  refine (cont hs h t).sub ?_
  split_ifs
  · simp [bill]
    exact (continuous_const.add (continuous_finsetSum _ fun i _ =>
      (continuous_rk.comp (continuous_apply i)).mul continuous_const)).sub continuous_const
  exact continuous_const

end OAI.NumberTheory.Langlands
