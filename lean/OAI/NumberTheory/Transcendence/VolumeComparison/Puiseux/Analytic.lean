module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Basic
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.NormalSeries
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Puiseux evaluation is holomorphic

Cf. `Geo.QC.Series` (polyannuli and coefficients with parameters; works by
establishing normal convergence from bounds at walls bracketing a point;
includes monomial analyticity at universe 0). Here use absolute convergence
at just an outer corner and the pole bounds to get
`Exponential.Siegel.NormalSeries` normality directly; include differentiability of
monomials via `DifferentiableAt.zpow`.
See CompositeHeights notes for diligence and credits.
-/

public section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open Filter Topology OAI.NumberTheory.Transcendence

private lemma coordinateWall {z b : ℂ} (h : ‖z‖ < ‖b‖) (m : ℤ) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 z, ∀ n : ℤ,
      m ≤ n → (z = 0 → 0 ≤ n) →
      (y ≠ 0 ∨ 0 ≤ n) ∧ ‖y ^ n‖ ≤ ‖b ^ n‖ * C := by
  have hb : 0 < ‖b‖ := (norm_nonneg z).trans_lt h
  have lt : ∀ᶠ y in 𝓝 z, ‖y‖ < ‖b‖ :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds h)
  by_cases hz : z = 0
  · refine ⟨1, ?_⟩
    filter_upwards [lt] with y hy n hn hn'
    rw [norm_zpow, norm_zpow, mul_one]
    exact ⟨.inr (hn' hz), zpow_le_zpow_left₀ (hn' hz) (norm_nonneg _) hy.le⟩
  let F (y : ℂ) := (‖y‖ / ‖b‖)^m
  have hc : ContinuousAt F z :=
    (continuous_norm.div_const _).continuousAt.zpow₀ m
      (.inl (div_ne_zero (norm_ne_zero_iff.mpr hz) hb.ne'))
  refine ⟨F z + 1, ?_⟩
  filter_upwards [lt, eventually_ne_nhds hz,
    hc.eventually (gt_mem_nhds (lt_add_one (F z)))] with y hy ne Fy n mn _
  refine ⟨.inl ne, ?_⟩
  rw [norm_zpow, norm_zpow, ← div_le_iff₀' (zpow_pos hb n), ← div_zpow]
  exact (zpow_le_zpow_right_of_le_one₀ (div_pos (norm_pos_iff.mpr ne) hb)
    ((div_le_one hb).mpr hy.le) mn).trans Fy.le

variable {J K : Type*} [Fintype J] [CommRing K]
variable {z b : J → ℂ} {σ : K →+* ℂ} {f : Puiseux J K}

lemma Absolute.normalSeriesAt (h : Absolute σ b f) (hb : ∀ j, ‖z j‖ < ‖b j‖)
    (hz : ∀ i ∈ f.support, ∀ j, z j = 0 → 0 ≤ i j) :
    Analytic.NormalSeriesAt (fun i y => term σ y f i) z := by
  classical
  obtain ⟨m, hm⟩ := bddBelow f
  choose C H using fun j => coordinateWall (hb j) (m j)
  refine ⟨_, h.summable.mul_right (∏ j, C j), ?_⟩
  filter_upwards [eventually_all.mpr fun j =>
    (continuous_apply j).continuousAt (x := z) |>.eventually (H j)] with y hy i
  unfold term mon
  by_cases h0 : f.coeff i = 0
  · simp [h0]
  have hi (j) := hy j (i j) (hm h0 j) (hz i h0 j)
  constructor
  · have hd (j) : DifferentiableAt ℂ (fun x => x j ^ i j) y :=
      (differentiableAt_apply j y).zpow (hi j).1
    exact (HasFDerivAt.finsetProd fun j _ => (hd j).hasFDerivAt).differentiableAt.const_mul _
  · rw [norm_mul, norm_mul, mul_assoc, norm_prod, norm_prod, ← Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => (hi j).2)) (norm_nonneg _)

/-- Evaluation is holomorphic in the interior, away from poles. -/
lemma Absolute.holomorphic (h : Absolute σ b f) (hb : ∀ j, ‖z j‖ < ‖b j‖)
    (hz : ∀ i ∈ f.support, ∀ j, z j = 0 → 0 ≤ i j) :
    DifferentiableAt ℂ (fun x => eval σ x f) z :=
  (h.normalSeriesAt hb hz).differentiableAt

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
