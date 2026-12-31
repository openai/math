module

public import OAI.NumberTheory.Langlands.Mean.Tight
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import OAI.NumberTheory.Langlands.MeanLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
Means associated to probability mass functions.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Mean

open Set Filter

variable {α : Type*}

variable (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)

include hp hs

private lemma summable_mul {f : α → ℝ} (hf : HasBound f) :
    Summable fun x ↦ p x * f x := by
  obtain ⟨C, h⟩ := hf.abs_le
  refine (hs.summable.mul_right C).of_norm_bounded fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp x)]
  exact mul_le_mul_of_nonneg_left (h x) (hp x)

private lemma exists_series : ∃ μ : Mean α, ∀ f, HasBound f → μ f = ∑' x, p x * f x := by
  apply exists_extend (fun f ↦ ∑' x, p x * f x)
  · intro f g hf hg
    simp only [mul_add]
    exact (summable_mul p hp hs hf).tsum_add (summable_mul p hp hs hg)
  · intro f hf c
    simp only [mul_left_comm _ c, tsum_mul_left]
  · intro c
    rw [(hs.mul_right c).tsum_eq, one_mul]
  · intro f g hf hg h
    exact (summable_mul p hp hs hf).tsum_le_tsum
      (fun x ↦ mul_le_mul_of_nonneg_left (h x) (hp x)) (summable_mul p hp hs hg)

/-- Mean with the given weights. -/
def series : Mean α := (exists_series p hp hs).choose

lemma series_apply {f : α → ℝ} (hf : HasBound f) :
    series p hp hs f = ∑' x, p x * f x :=
  (exists_series p hp hs).choose_spec _ hf

lemma hasSum_series {f : α → ℝ} (hf : HasBound f) :
    HasSum (fun x ↦ p x * f x) (series p hp hs f) := by
  rw [series_apply p hp hs hf]
  exact (summable_mul p hp hs hf).hasSum

lemma mass_series (s : Set α) :
    (series p hp hs).mass s = ∑' x, s.indicator p x := by
  classical
  rw [mass, series_apply p hp hs ((HasBound.const _).indicator _)]
  simp only [indicator_apply, mul_ite, mul_one, mul_zero]

lemma mass_series_finset (s : Finset α) :
    (series p hp hs).mass s = ∑ x ∈ s, p x := by
  rw [mass_series, tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun x hx ↦ indicator_of_mem (show x ∈ (s : Set α) from hx) p
  · exact fun x hx ↦ indicator_of_notMem (show x ∉ (s : Set α) from hx) p

lemma mass_series_singleton (a : α) : (series p hp hs).mass {a} = p a := by
  simpa only [Finset.coe_singleton, Finset.sum_singleton] using mass_series_finset p hp hs {a}

lemma atomic_series : (series p hp hs).Atomic := by
  intro ε he
  obtain ⟨s, h⟩ := (hs.eventually (lt_mem_nhds (sub_lt_self 1 he))).exists
  exact ⟨s, s.finite_toSet, by rw [mass_series_finset]; exact h⟩

end OAI.NumberTheory.Langlands.Mean
