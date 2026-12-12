module

public import OAI.Yamabe.CountTransfer.Compatibility
public import OAI.Yamabe.CountTransfer.Sectors
public import OAI.Yamabe.Localization.SmallEnergyBounds
import OAI.Yamabe.Localization.RestrictClosedSolutions
import OAI.Yamabe.Localization.GaugeReduction
import OAI.Yamabe.CountTransfer.Gluing
import OAI.Yamabe.Localization.CapEnergyBounds
import OAI.Yamabe.Localization.FlatLimit

/-!
Small energy gives uniform curvature control on the cap by comparison with the flat limiting
solution.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.Localization.Seam.SeamRestriction

open Manifolds Monopole TorusCap
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

private theorem tiny_cap {S : Set Slope} (hS : S.Finite) (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ p ∈ S, ∀ t ∈ p.labels, ∀ w y, CapAndCollarData L p t ε w y →
      ∀ r, ‖(DiskBundle.equation p).Fplus capB y.A r‖ +
        ‖(DiskBundle.equation p).Fminus capB y.A r‖ ≤ δ := by
  apply reduce hS (CapAndCollarData L)
    (fun p _ _ y => ∀ r, ‖(DiskBundle.equation p).Fplus capB y.A r‖ +
      ‖(DiskBundle.equation p).Fminus capB y.A r‖ ≤ δ)
  intro p t ht l ε w y hε hs
  obtain ⟨a, u, z, d, h⟩ := patch_pair ht hε hs
  exact (smallEnergy_limitSmall Bundle.regular_one (DiskBundle.collar_compatible (Slope.root_labels ht)).validEquation hε
    (.of_forall fun i => ⟨(hs i).smooth, (hs i).bound⟩) isOpen_univ
    (h.gauges.mono fun _ hi => hi.gaugeOn) h.conv
      _ isCompact_univ (Set.subset_univ _) δ hδ).mono fun _ hi r => hi r trivial

theorem _root_.OAI.Yamabe.Localization.Seam.exists_cap_small (j : ℕ) (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (s : CountTransfer) (p : FillingSide) (B : Bundle (s.filling p) SpinGaugeGroup) (v : DiskBundle → SpinGaugeGroup) (z : Configuration (s.filling p)),
      s.index = j → s.Compatible → s.Mark p B v → B.SmoothConfig ⊤ z → (s.equation p).operator B z = 0 →
      SmallEnergyOn (s.equation p) B z L ε ((s.glue p).tube.range ∪ Set.range (s.glue p).right) →
      ∀ w : DiskBundle,
        ‖(s.equation p).Fplus B z.A ((s.glue p).right w)‖ +
        ‖(s.equation p).Fminus B z.A ((s.glue p).right w)‖ ≤ δ := by
  obtain ⟨ε, hε, H⟩ := tiny_cap (Set.finite_range (FillingSide.slope j)) L hδ
  refine ⟨_, hε, ?_⟩
  rintro s p B v z rfl hs hm hz hsol hd w
  obtain ⟨t, ht⟩ := (s.slope p).labels_nonempty
  obtain ⟨e, he, u, fr, hf⟩ := hs.unfill hm ht
  have h := H (s.slope p) ⟨p, rfl⟩ t ht _ _ (closed_sight hs hf hz hsol hd) w
  have heq := curvSize_right (hf.glueReady hs) hz w
  rw [hf.rightEq hs] at heq
  exact le_trans heq.ge h

end Yamabe.Localization.Seam.SeamRestriction

end

end

end OAI
