module
public import OAI.Yamabe.Sobolev.Modes
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace OAI

public section
noncomputable section
namespace Yamabe.Sobolev

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {s t : ℝ}

open Filter Topology

lemma tendsto_frequencyWeight_cofinite (hs : s < 0) : Tendsto
    (frequencyWeight (ι:=ι) s) cofinite (𝓝 0) := by
  rw [← cocompact_eq_cofinite]
  have hg : Tendsto (fun n : ι → ℤ => 1 + ‖n‖) (cocompact _) atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one) tendsto_norm_cocompact_atTop
  unfold frequencyWeight
  simpa only [neg_neg, Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr hs)).comp hg

namespace Modes

open Classical in
lemma coef_single (n : ι → ℤ) (x : E) (k : ι → ℤ) :
    (single (s:=s) n x).coef k = if k = n then x else 0 := by
  by_cases hk : k = n
  · simp [hk]
  · rw [ite_eq_right hk, coef_single_of_ne hk]

lemma hasSum_lower (hst : t < s) :
    HasSum (fun n => (single (s:=t) n).comp (coefL n)) (lower (ι:=ι) (E:=E) hst.le) := by
  classical
  change Tendsto (fun u => ∑ n ∈ u, (single n).comp (coefL n)) atTop (𝓝 (lower hst.le))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := eventually_cofinite.mp
    ((tendsto_frequencyWeight_cofinite (ι:=ι) (sub_neg.mpr hst)).eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [eventually_ge_atTop h.toFinset] with u hu
  rw [dist_comm, dist_eq_norm_sub]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le ?_)
    (half_lt_self hε)
  intro a
  refine norm_le_of_weighted_coef_le a _ (half_pos hε).le ?_
  intro n
  simp only [sub_apply, sum_apply, ContinuousLinearMap.comp_apply, coefL_apply, coef_sub,
    coef_lower, coef_sum, Pi.sub_apply, Finset.sum_apply, coef_single, Finset.sum_ite_eq]
  by_cases hn : n ∈ u
  · rw [ite_eq_left hn, sub_self, norm_zero, mul_zero]
    exact mul_nonneg (half_pos hε).le (mul_nonneg (frequencyWeight_pos _ _).le (norm_nonneg _))
  rw [ite_eq_right hn, sub_zero, ← mul_assoc]
  have he : frequencyWeight (t - s) n < ε / 2 :=
    not_not.mp fun hne => hn (hu (h.mem_toFinset.mpr hne))
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact calc
    frequencyWeight t n = frequencyWeight (t - s) n * frequencyWeight s n := by rw [← frequencyWeight_add, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right he.le (frequencyWeight_pos _ _).le

lemma isCompactOperator_lower [FiniteDimensional ℝ E] (hst : t < s) :
    IsCompactOperator (lower (ι:=ι) (E:=E) hst.le) := by
  refine isCompactOperator_of_tendsto (hasSum_lower hst) (Eventually.of_forall ?_)
  classical
  intro u
  induction u using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompactOperator_zero
  | insert n u h ih =>
    rw [Finset.sum_insert h]
    exact ((isCompactOperator_of_locallyCompactSpace_rng (single n)).comp_clm (coefL n)).add ih

open TopologicalSpace

lemma dense_exists_coef :
    Dense {f : Modes ι E s | ∀ t, ∃ g : Modes ι E t, g.coef = f.coef} := by
  intro f
  refine isClosed_closure.mem_of_tendsto f.hasSum_single (Eventually.of_forall fun u => ?_)
  apply subset_closure
  intro t
  refine ⟨∑ n ∈ u, single n (f.coef n), ?_⟩
  funext n
  simp only [coef_sum, Finset.sum_apply, coef_single]

lemma denseRange_lower (h : t ≤ s) : DenseRange (lower (ι:=ι) (E:=E) h) := by
  apply dense_exists_coef.mono
  intro f hf
  obtain ⟨g, hg⟩ := hf s
  refine ⟨g, ?_⟩
  ext n
  rw [coef_lower, hg]

instance [SecondCountableTopology E] : SecondCountableTopology (Modes ι E s) := by
  have : SeparableSpace (Modes ι E s) := by
    let f (u : Finset (ι → ℤ)) (x : (ι → ℤ) → E) : Modes ι E s := ∑ n ∈ u, single n (x n)
    have hs : IsSeparable (⋃ u, Set.range (f u)) :=
      isSeparable_iUnion.mpr (fun u => isSeparable_range (by unfold f; fun_prop))
    obtain ⟨S, hS, hs⟩ := hs
    refine ⟨S, hS, fun a => ?_⟩
    refine isClosed_closure.mem_of_tendsto a.hasSum_single (Eventually.of_forall fun u => ?_)
    exact hs (Set.mem_iUnion.mpr ⟨u, a.coef, rfl⟩)
  infer_instance

end Modes

end Yamabe.Sobolev

end

end

end OAI
