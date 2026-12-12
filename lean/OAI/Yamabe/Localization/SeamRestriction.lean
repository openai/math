module

public import OAI.Yamabe.Localization.SeamRestrictionConditions
public import OAI.Yamabe.Localization.SeamMatchingInput
public import OAI.Yamabe.CountTransfer.Compatibility
public import OAI.Yamabe.Localization.ExteriorConditions
import OAI.Yamabe.Localization.BoundaryGaugeLift
import OAI.Yamabe.Localization.RestrictClosedSolutions
import OAI.Yamabe.Manifolds.Bundle.Basic

/-!
Uniform seam estimates for restrictions of closed solutions at a prescribed filling index.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.Localization.Seam.SeamRestriction

open Manifolds Monopole TorusCap TorusCap.Boundary.Collar Gauge
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

theorem _root_.OAI.Yamabe.Localization.Seam.produce_capture (j : ℕ) (L : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ s : CountTransfer, s.index = j → s.Compatible → RestrictionData s L δ → OrbitDistanceControl s → RestrictionEstimates s ρ := by
  obtain ⟨δ, hδ, H⟩ := gaugedTrace (Set.finite_range (FillingSide.slope j)) L hρ
  refine ⟨_, hδ, ?_⟩
  intro s idx hs hi hcl p t e B v u fr _ _ ht he hm hf x hsm hsol hmark
  subst j
  obtain ⟨hd, hc, hA, hB⟩ := hi ht he hm hf _ hsm hsol
  have hreb := H (s.slope p) ⟨p, rfl⟩ t ht _ _
    ⟨closed_sight hs hf hsm hsol hd, hmark, hA, hB⟩
  have hr := hf.glueReady hs
  have hw := collar_width hs p
  obtain ⟨g, hg, hfine⟩ := lift_gaugedTrace hr.glue.tube (s.glue p).tube_side hw
    hr.bundle.whole x hreb
  obtain ⟨hneg, hpos⟩ := split_size hr.glue hr.bundle (by rw [hw]; norm_num) hfine
  rw [hs.left_collar p] at hneg
  rw [hs.right_collar p] at hpos
  exact ⟨g, hg, coulomb hr.whole hfine,
    ⟨lt_of_eq_of_lt (split_clamp hr.glue hr.bundle _ (hcl.invariant e he) x g) hc,
      hneg⟩, hpos⟩

end Yamabe.Localization.Seam.SeamRestriction

end

end

end OAI
