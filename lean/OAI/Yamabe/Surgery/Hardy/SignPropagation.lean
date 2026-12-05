module

public import OAI.Yamabe.Surgery.HardyProperties
import OAI.Yamabe.Surgery.Hardy.OppositeSeams
import OAI.Yamabe.Surgery.Hardy.Volume
import OAI.Yamabe.Localization.PantsSignEstimate

namespace OAI

/-!
# Applying the propagation theorem

The widths, cost constants, sign inequality constant and thresholds
are chosen independently of all other geometric data.
-/

set_option autoImplicit false

noncomputable section
namespace Yamabe.Surgery.Hardy

open Set Filter Topology MeasureTheory
open Manifolds Monopole
open scoped Yamabe.NormedInstances

open Localization.Propagation

namespace SignTestData

venues X E
variable [Boundaryless X] [CompactSpace X]
variable {c : TransferGeometry X} (u : SignTestData c)

omit [Boundaryless X] in
theorem integral_s :
    ∫ x, u.s x ∂c.g.volumeMeasure =
      (∫ z, u.value (inc false z) ^ 2 ∂μ.prod μ) +
      ∫ z, u.value (inc true z) ^ 2 ∂μ.prod μ := by
  apply c.volume.integral_eq (g := fun b z ↦ u.value (inc b z) ^ 2) u.test.continuous_s
  intro b
  filter_upwards [c.ae_inc b] with z hz using u.value_sq (interior_subset hz)

omit [Boundaryless X] in
theorem integral_e :
    ∫ x, u.e x ∂c.g.volumeMeasure =
      (∫ z, u.energyDensity (inc false z) ∂μ.prod μ) +
      ∫ z, u.energyDensity (inc true z) ∂μ.prod μ := by
  apply c.volume.integral_eq (g := fun b z ↦ u.energyDensity (inc b z)) u.test.continuous_e
  intro b
  filter_upwards [c.ae_inc b] with z hz using u.energyDensity_eq (interior_subset hz)

end SignTestData

theorem eventual_scales (K : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ R in atTop,
      K * Real.exp (-1.005 * R) ≤ ToricCorner.thin R 1 ∧ ToricCorner.thin R 1 ≤ r := by
  filter_upwards [
    ToricCorner.eventually_mul_thin_lt (by norm_num : (1:ℝ) < 1.005) K,
    ToricCorner.eventually_thin zero_lt_one hr]
    with R h k using ⟨h.le, k.le⟩

public theorem hardy_transfer {C C' r₀ : ℝ}
    (hC : 1 ≤ C) (hC' : 1 ≤ C') (hr₀ : 0 < r₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ R in atTop, HardyTransfer C C' r₀ R K := by
  let r := min r₀ Seam.rotLo
  have hr : 0 < r := lt_min hr₀ (by norm_num [Seam.rotLo])
  let A := max C' r⁻¹
  have hA : 1 ≤ A := hC'.trans (le_max_left _ _)

  have estimate : SignEstimate μ (SignTestData.slice C) A Klein.width :=
    signEstimate_pants (zero_le_one.trans hA) width_pos (zero_le_one.trans hC)
  obtain ⟨K,hK, h⟩ := estimate
  refine ⟨max K 1, le_max_right _ _, ?_⟩
  filter_upwards [eventual_scales K hr] with R hR

  intro X E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o g a ι wall d hv hc he
  have he' : ExceptionalHardyBound ι g R A r := by
    intro s hs z hx hy
    have hs' : Ico (0:ℝ) r ⊆ Ico 0 r₀ :=
      Ico_subset_Ico_right (min_le_left _ _)
    obtain ⟨h₁,h₂⟩ := he s hs z (hs' hx) (hs' hy)
    exact ⟨h₁.trans (le_max_left _ _), h₂.trans (le_max_left _ _)⟩
  let c : TransferGeometry X :=
    ⟨C, A, r, R, o, g, a, ι, wall, d, hv, hc, he', hR.2, min_le_right _ _,
      hA, le_max_right _ _⟩
  refine ⟨?_, c.volume_total⟩

  intro f s e test small
  let u : SignTestData c := ⟨f, s, e, test⟩
  have hnonneg : 0 ≤ ∫ x, e x ∂g.volumeMeasure := integral_nonneg test.e_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg)
  refine (u.integral_s).le.trans ?_
  exact h c.L c.L_pos _ _ _ _
    (u.goodBlock false) (u.goodBlock true)
    (u.bridges 1 (.inl rfl)) (u.bridges (-1) (.inr rfl))
    _ u.integral_e.symm.le ((mul_le_mul_of_nonneg_left small hK.le).trans hR.1)

end Yamabe.Surgery.Hardy

end

end OAI
