module

public import OAI.Yamabe.TorusCap.SpectralAnalysis.Normalize

namespace OAI

/-!
# L² energies
-/

namespace Yamabe.TorusCap.SpectralAnalysis
public noncomputable section

open Monopole Manifolds Sobolev OAI.Yamabe.Boundary Spectrum
open Gauge (gaugeOrder)
open TangentialTrace (SpectralComponent projection grad energyB)
open FullTrace (plus minus lowMode ofTan tan reflect)
open scoped RealInnerProductSpace Topology NormedInstances

set_option maxSynthPendingDepth 8

lemma hasSum_l2 (u v : TangentialTrace) :
    HasSum (fun k => ⟪TangentialTrace.block k u, TangentialTrace.block k v⟫ / 2) (∫ y, ⟪u y, v y⟫) := by
  simpa only [TangentialTrace.cfPair_eq_block] using hasSum_cfPair_inner u.continuous v.continuous

lemma l2inner_proj (t : TorusAngles) (s : SpectralComponent) (u v : TangentialTrace) :
    (∫ y, ⟪projection t s u y, v y⟫) = ∫ y, ⟪u y, projection t s v y⟫ := by
  apply (hasSum_l2 ..).unique
  apply (hasSum_l2 ..).congr_fun
  intro k
  rw [block_proj, block_proj, (slab k).inner_P]

lemma hasSum_energyB (t) (u v : TangentialTrace) :
    HasSum (fun k => ⟪hessianBlock t k (TangentialTrace.block k u), TangentialTrace.block k v⟫ / 2) (energyB t u v) := by
  simpa only [cf_B, TangentialTrace.cfPair_eq_block, energyB] using
    hasSum_cfPair_inner (continuous_B t u) v.continuous

lemma energyB_proj (t : TorusAngles) (s : SpectralComponent) (u v : TangentialTrace) :
    energyB t (projection t s u) v = energyB t u (projection t s v) := by
  apply (hasSum_energyB ..).unique
  apply (hasSum_energyB ..).congr_fun
  intro k
  rw [block_proj, block_proj, (slab k).B_comm, (slab k).inner_P]

lemma energyB_proj_lowMode (t r : TorusAngles) (u v : TangentialTrace) :
    energyB t (projection r .low u) v = energyB t u (projection r .low v) := by
  apply (hasSum_energyB ..).unique
  apply (hasSum_energyB ..).congr_fun
  intro k
  rw [block_proj, block_proj, (slab k).comm_B, (slab k).inner_P]

lemma energy_gap (r s) (ε : ℝ)
    (hs : (s = SpectralComponent.positive ∧ ε = 1) ∨ (s = SpectralComponent.negative ∧ ε = -1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 r, ∀ u : TangentialTrace, projection t s u = u → projection r .low u = 0 →
      c * (∫ y, ‖u y‖ ^ 2) ≤ ε * energyB t u u := by
  obtain ⟨c, hc, h⟩ := polar.gap r (fun k => inv_le_one_of_one_le₀ (one_le_mu k))
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with t ht u hu hr
  specialize ht (ofTan u) (by rw [lowMode_ofTan, hr, map_zero])
  simp_rw [← real_inner_self_eq_norm_sq]
  refine hasSum_le ?_ ((hasSum_l2 u u).mul_left c) ((hasSum_energyB t u u).mul_left ε)
  intro k
  specialize ht k
  rw [FullTrace.block_ofTan] at ht
  rw [← mul_div_assoc, ← mul_div_assoc, real_inner_self_eq_norm_sq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (slab k).energy hs _ ht
  rw [← block_proj, hu]

lemma energyB_pos_gap (r : TorusAngles) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 r,
      ∀ u : TangentialTrace, projection t .positive u = u → projection r .low u = 0 →
        c * (∫ y, ‖u y‖ ^ 2) ≤ energyB t u u := by
  simpa only [one_mul] using energy_gap r .positive 1 (.inl ⟨rfl, rfl⟩)

lemma energyB_neg_gap (r : TorusAngles) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 r,
      ∀ u : TangentialTrace, projection t .negative u = u → projection r .low u = 0 →
        c * (∫ y, ‖u y‖ ^ 2) ≤ -energyB t u u := by
  simpa only [neg_one_mul] using energy_gap r .negative (-1) (.inr ⟨rfl, rfl⟩)

lemma energyB_pos_nonneg (t : TorusAngles) (u : TangentialTrace) :
    0 ≤ energyB t (projection t .positive u) (projection t .positive u) := by
  obtain ⟨c, hc, h⟩ := energyB_pos_gap t
  exact (mul_nonneg hc.le (MeasureTheory.integral_nonneg (fun _ => sq_nonneg _))).trans
    (h.self_of_nhds _ (idem_proj t .positive u) (by rw [proj_proj, ite_eq_right (by decide)]))

lemma hasSum_aug (t) (u : FullTrace) :
    HasSum (fun k => ⟪BoundaryFiber.hessianBlock t k (Modes.block k u), Modes.block k u⟫ / 2)
      (∫ y, ⟪BoundaryFiber.boundaryHessian t u.eval y, u.eval y⟫) := by
  simpa only [cf_D, cf_ft] using hasSum_cfPair_inner (continuous_D t u) (continuous_ft u)

lemma energy_nonneg {t : TorusAngles} {u : FullTrace} (hu : minus t u = 0) :
    0 ≤ ∫ y, ⟪BoundaryFiber.boundaryHessian t u.eval y, u.eval y⟫ := by
  refine hasSum_le ?_ hasSum_zero (hasSum_aug t u)
  intro k
  exact div_nonneg
    (Spectrum.nonneg (BoundaryFiber.hessianBlock_symm t k) (by rw [← block_minus, hu, map_zero]))
    (by norm_num)

lemma energy_nonpos {t : TorusAngles} {u : FullTrace}
    (hp : TangentialTrace.projection t .positive (tan u) = 0) (hl : TangentialTrace.projection t .longitudinal (tan u) = 0) :
    (∫ y, ⟪BoundaryFiber.boundaryHessian t u.eval y, u.eval y⟫) ≤ 0 := by
  refine hasSum_le ?_ (hasSum_aug t u) hasSum_zero
  intro k
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  apply (slab k).incoming_nonpos
  · rw [← FullTrace.block_tan, ← block_proj, hp, map_zero]
  · rw [← FullTrace.block_tan, ← block_proj, hl, map_zero]

end
end Yamabe.TorusCap.SpectralAnalysis

end OAI
