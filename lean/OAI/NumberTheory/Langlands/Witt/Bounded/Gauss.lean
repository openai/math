module

public import OAI.NumberTheory.Langlands.Witt.Bounded.GaussPower

import OAI.NumberTheory.Langlands.Witt.Laurent.Carry
import Mathlib.Topology.Algebra.Polynomial

/-!
# Gauss norms of bounded rational Witt vectors

Here we finish with continuity of the Teichmüller map, using ordinary
continuity of polynomials.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Witt.Bounded
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]
variable {s : ℝ} (hs : 0 < s)

open Polynomial

private lemma diff (x y : R) :
    (teich p y - teich p x).toLaurent =
      Laurent.of (WittVector.teichmuller p y - WittVector.teichmuller p x) := by
  simp [Laurent.teich_def]

private lemma digit_neg_index (x y : R) (i : ℤ) (hi : i < 0) :
    (teich p y - teich p x).digit i = 0 := by
  rw [digit, diff, Laurent.digit_of_neg _ hi]

private lemma tendsto_digit (x : R) (i : ℤ) :
    Tendsto (fun y => (teich p y - teich p x).digit i) (𝓝 x) (𝓝 0) := by
  by_cases hi : i < 0
  · simp [digit_neg_index _ _ i hi]
  lift i to ℕ using not_lt.mp hi
  let f := (WittVector.teichmuller p X - WittVector.teichmuller p (C x)).coeff i
  have h (y : R) : f.eval y = (teich p y - teich p x).digit i ^ p ^ i := by
    change (evalRingHom y) ((WittVector.teichmuller p X -
      WittVector.teichmuller p (C x)).coeff i) = _
    rw [← WittVector.map_coeff, map_sub, WittVector.map_teichmuller,
      WittVector.map_teichmuller, digit, diff, Laurent.digit_of_nat, WittVector.digit_pow]
    simp
  have hx : f.eval x = 0 := by simp [h, (Fact.out : p.Prime).ne_zero]
  have ht : Tendsto (fun y => f.eval y) (𝓝 x) (𝓝 0) := hx ▸ f.continuous.tendsto x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp ht _ (pow_pos hε (p^i))] with y hy
  rw [dist_zero_right]
  rw [dist_zero_right, h, norm_pow_eq] at hy
  exact lt_of_not_ge fun he => hy.not_ge (pow_le_pow_left₀ hε.le he _)

private lemma digit_bound {x y : R} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) (i : ℤ) :
    ‖(teich p y - teich p x).digit i‖ ≤ c := by
  have h (z : R) (hz : ‖z‖ ≤ c) (j : ℤ) : ‖(Laurent.teich p z).digit j‖ ≤ c := by
    rw [Laurent.digit_teich]
    split
    · exact hz
    · exact norm_zero.trans_le ((norm_nonneg _).trans hz)
  rw [digit, map_sub, toLaurent_teich, toLaurent_teich, sub_eq_add_neg]
  exact Laurent.digit_add_le (h y hy) (Laurent.digit_neg_le (h x hx)) i

include hs

public lemma tendsto_teich (x : R) :
    Tendsto (fun y => gauss s (teich p y - teich p x)) (𝓝 x) (𝓝 0) := by
  obtain ⟨c,hc⟩ := exists_gt ‖x‖
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun i : ℤ => (p : ℝ)^(-i) * c^s) atTop (𝓝 0) := by
    simpa using (tendsto_gauss_factor p).mul_const (c^s)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  have small : ∀ᶠ y in 𝓝 x, ∀ i ∈ Set.Ico 0 n, weight s (teich p y - teich p x) i < ε := by
    refine (Set.finite_Ico _ _).eventually_all.mpr fun i _ => ?_
    have h : Tendsto (fun y => weight s (teich p y - teich p x) i) (𝓝 x) (𝓝 0) := by
      simpa [weight, hs.ne'] using ((tendsto_digit (p := p) x i).norm.rpow_const
        (.inr hs.le)).const_mul ((p : ℝ)^(-i))
    exact h.eventually (gt_mem_nhds hε)
  filter_upwards [small, (continuous_norm.tendsto x).eventually (gt_mem_nhds hc)] with y hy hyc
  obtain ⟨i,hi⟩ := exists_weight_eq_gauss hs (teich p y - teich p x)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gauss_nonneg hs _), ← hi]
  by_cases hin : i < n
  · by_cases hi0 : i < 0
    · simpa [weight, digit_neg_index _ _ i hi0, hs.ne']
    · exact hy i ⟨not_lt.mp hi0, hin⟩
  · refine lt_of_le_of_lt ?_ (hn i (not_lt.mp hin))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (digit_bound hc.le hyc.le i) hs.le) (by positivity)

end OAI.NumberTheory.Langlands.Witt.Bounded
