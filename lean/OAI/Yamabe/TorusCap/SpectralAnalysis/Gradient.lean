module

public import OAI.Yamabe.TorusCap.SpectralAnalysis.Normalize

namespace OAI

/-!
# Longitudinal projection and intertwiners
-/

namespace Yamabe.TorusCap.SpectralAnalysis
public noncomputable section

open Monopole Manifolds Sobolev OAI.Yamabe.Boundary Spectrum
open Gauge (gaugeOrder)
open TangentialTrace (SpectralComponent projection grad energyB)
open FullTrace (plus minus lowMode ofTan tan reflect)
open scoped RealInnerProductSpace Topology NormedInstances

set_option maxSynthPendingDepth 8

lemma longitudinal_grad (t ξ) : projection t .longitudinal (grad t ξ) = grad t ξ :=
  TangentialTrace.ext_block fun k => by rw [block_proj, TangentialTrace.block_grad, (slab k).longitudinal_grad]

lemma proj_longitudinal_eq_self_iff (t : TorusAngles) (u : TangentialTrace) :
    projection t .longitudinal u = u ↔ ∃ ξ, grad t ξ = u := by
  refine ⟨fun h => ?_, ?_⟩
  · have hs : projection t .low u = 0 := by
      rw [← h, proj_proj, ite_eq_right (by decide)]
    obtain ⟨x, hx⟩ := polar.solve (show lowMode t (ofTan u) = 0 by rw [lowMode_ofTan, hs, map_zero])
    refine ⟨- ((muDrop (gaugeOrder+1)).symm (FullTrace.normal x)), TangentialTrace.ext_block fun k => ?_⟩
    rw [TangentialTrace.block_grad, map_neg, block_up, FullTrace.normal, Modes.block_map]
    apply (slab k).solve (t := t) (y := Modes.block k x)
    · exact (block_Q ..).symm.trans (by rw [hx, FullTrace.block_ofTan])
    · rw [← block_proj, h]
  · rintro ⟨ξ, rfl⟩
    exact longitudinal_grad ..

lemma proj_intertwine {t₁ t₂ : TorusAngles} (A : TangentialTrace →L[ℝ] TangentialTrace)
    (hB : ∀ (u : TangentialTrace) (μ : ℝ), (∀ y, boundaryHessian t₁ u y = μ • u y) →
      ∀ y, boundaryHessian t₂ (A u) y = μ • A u y)
    (hP : ∀ u : TangentialTrace, Parallel t₁ u → Parallel t₂ (A u))
    (hG : ∀ ξ, ∃ η, A (grad t₁ ξ) = grad t₂ η)
    (s : SpectralComponent) (u : TangentialTrace) :
    projection t₂ s (A u) = A (projection t₁ s u) := by
  classical
  have fixedPi (S : Set ℝ) : TangentialTrace.spectral t₂ S ∘L A ∘L TangentialTrace.spectral t₁ S =
      A ∘L TangentialTrace.spectral t₁ S := by
    apply (tr_dec t₁).clm_ext
    intro x μ hx
    simp only [tr_eq, ContinuousLinearMap.comp_apply, (tr_dec t₁).eigen hx]
    split
    · rename_i hμ
      have hy := (tr_eigen t₂ _ _).mp (hB x μ ((tr_eigen t₁ x μ).mpr hx))
      rw [(tr_dec t₂).eigen hy, ite_eq_left hμ]
    · rw [map_zero, map_zero]
  apply slots.intertwine
  intro r x
  cases r with
  | positive =>
    rw [TangentialTrace.projection_pos_def, TangentialTrace.projection_pos_def]
    exact DFunLike.congr_fun (fixedPi _) x
  | negative =>
    rw [TangentialTrace.projection_neg_def, TangentialTrace.projection_neg_def]
    exact DFunLike.congr_fun (fixedPi _) x
  | low =>
    rw [proj_lowMode_eq_self_iff]
    apply hP
    rw [← proj_lowMode_eq_self_iff, idem_proj]
  | longitudinal =>
    obtain ⟨ξ, e⟩ := (proj_longitudinal_eq_self_iff ..).mp (idem_proj t₁ .longitudinal x)
    obtain ⟨η, f⟩ := hG ξ
    rw [← e, f, longitudinal_grad]

end
end Yamabe.TorusCap.SpectralAnalysis

end OAI
