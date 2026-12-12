module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.LocalPrices

/-!
# Interpolation for TensorSeries

TR seam. Strengthened to share Reprise's explicit error cost (from
Stencil); retaining old form here by argument from SpectatorFieldCosts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open Puiseux Tensor PeriodBounds ExactCosts Arith Filter

open scoped Classical in
def inkLossAux {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (v : RPlace) (t : ℝ) : ℝ :=
  let s := insert 0 L.finite_supp.toFinset
  t + Fintype.card X * (Flat.width s + if v = none then t else 0)

class Listen : Prop where
  sharp {J K X : Type} [Fintype J] [Field K] [Fintype X] [Nonempty X]
    {v : RPlace} {t : ℝ} (P : Warm v t) (L : Layout Plane X)
    (σ : K →+* completedAt v) (F : X → Puiseux J K)
    (z : J → completedAt v) (hz : ∀ j, z j ≠ 0) (hF : ∀ x, Absolute σ z (F x))
    (M : ℝ)
    (h : ∀ u : J → completedAt v, (∀ j, ‖u j‖ = 1) →
      P.ρ L (fun x => Puiseux.eval σ (z * u) (F x)) ≤ Real.exp M) :
      ∀ l a,
        let c := fun x => (tpow F l x).coeff a
        c ≠ 0 →
          P.log (L.pow l) (σ ∘ c) + t * Real.log ‖mon z a‖ ≤
            l * M + inkLossAux L v t * Real.log (l + 1)

lemma inkSlope (a b c : ℝ) (h : a < b) :
    ∀ᶠ n : ℕ in atTop, c * Real.log (n+1) + n*a ≤ b*n := by
  -- OAI.NumberTheory.Transcendence.TensorRate.Chevron.Pool log_tiny inlined
  have small : Tendsto (fun n : ℕ => Real.log (n+1) / n) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0,
    (small.const_mul c).eventually (gt_mem_nhds (show c*0 < b-a by linarith))]
    with n hn hn'
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at hn'
  linarith

theorem Listen.eventual_bound [Listen] {J K X : Type} [Fintype J] [Field K] [Fintype X] [Nonempty X]
    {v : RPlace} {t : ℝ} (P : Warm v t) (L : Layout Plane X)
    (σ : K →+* completedAt v) (F : X → Puiseux J K)
    (z : J → completedAt v) (hz : ∀ j, z j ≠ 0) (hF : ∀ x, Absolute σ z (F x))
    (M : ℝ)
    (h : ∀ u : J → completedAt v, (∀ j, ‖u j‖ = 1) →
      P.ρ L (fun x => Puiseux.eval σ (z * u) (F x)) ≤ Real.exp M) :
      ∀ M' > M, ∀ᶠ l in atTop, ∀ a,
        let c := fun x => (tpow F l x).coeff a
        c ≠ 0 →
          P.log (L.pow l) (σ ∘ c) + t * Real.log ‖mon z a‖ ≤ M' * l := by
  intro M' hM
  filter_upwards [inkSlope M M' (inkLossAux L v t) hM] with l hl a
  intro c hc
  rw [add_comm] at hl
  exact (Listen.sharp P L σ F z hz hF M h l a hc).trans hl

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
