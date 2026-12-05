module
public import OAI.Yamabe.CountTransfer.Compatibility
public import OAI.Yamabe.CountTransfer.Sectors
public import OAI.Yamabe.Localization.SmallEnergyBounds
import OAI.Yamabe.Localization.RestrictClosedSolutions
import OAI.Yamabe.Localization.GaugeReduction
import OAI.Yamabe.CountTransfer.Gluing
import OAI.Yamabe.Localization.CapEnergyBounds
import OAI.Yamabe.Localization.FlatLimit

namespace OAI

public section
noncomputable section

set_option autoImplicit false

namespace Yamabe.Localization.Seam.SeamRestriction

open Manifolds Monopole TorusCap
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

private theorem tiny_cap (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ p : Slope, ∀ t ∈ p.labels, ∀ w y, CapAndCollarData L p t ε w y →
      ∀ r, ‖(DiskBundle.equation p).Fplus capB y.A r‖ +
        ‖(DiskBundle.equation p).Fminus capB y.A r‖ ≤ δ := by
  apply reduce (CapAndCollarData L)
    (fun p _ _ y => ∀ r, ‖(DiskBundle.equation p).Fplus capB y.A r‖ +
      ‖(DiskBundle.equation p).Fminus capB y.A r‖ ≤ δ)
  intro p t ht l ε w y hε hs
  obtain ⟨a,u,z,d,h⟩ := patch_pair ht hε hs
  exact (smallEnergy_limitSmall Bundle.regular_one (DiskBundle.collar_compatible (Slope.root_labels ht)).validEquation hε
    (.of_forall fun i => ⟨(hs i).smooth, (hs i).bound⟩) isOpen_univ
    (h.gauges.mono fun _ hi => hi.gaugeOn) h.conv
      _ isCompact_univ (Set.subset_univ _) δ hδ).mono fun _ hi r => hi r trivial

theorem cap_small (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (s : CountTransfer) (p : Slope) (B : Bundle (s.filling p) SpinGaugeGroup) (v : DiskBundle → SpinGaugeGroup) (z : Configuration (s.filling p)),
      s.Compatible → s.Mark p B v → B.SmoothConfig ⊤ z → (s.equation p).operator B z = 0 →
      SmallEnergyOn (s.equation p) B z L ε ((s.glue p).tube.range ∪ Set.range (s.glue p).right) →
      ∀ w : DiskBundle,
        ‖(s.equation p).Fplus B z.A ((s.glue p).right w)‖ +
        ‖(s.equation p).Fminus B z.A ((s.glue p).right w)‖ ≤ δ := by
  obtain ⟨ε, hε, H⟩ := tiny_cap L hδ
  refine ⟨_, hε, ?_⟩
  intro s p B v z hs hm hz hsol hd w
  obtain ⟨t,ht⟩ := p.labels_nonempty
  obtain ⟨e,he,u,fr,hf⟩ := hs.unfill hm ht
  have h := H p t ht _ _ (closed_sight hs hf hz hsol hd) w
  have heq := curvSize_right (hf.glueReady hs) hz w
  rw [hf.rightEq hs] at heq
  exact le_trans heq.ge h

end Yamabe.Localization.Seam.SeamRestriction

end
end
end OAI

namespace OAI

public section
set_option autoImplicit false

namespace Yamabe.Localization.Seam

open Manifolds Monopole TorusCap

/-- Uniform pointwise smallness on the cap, given small collar and cap energies.
Used in control of endpoint holonomies. -/
theorem exists_cap_small (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (s : CountTransfer) (p : Slope) (B : Bundle (s.filling p) SpinGaugeGroup) (v : DiskBundle → SpinGaugeGroup) (z : Configuration (s.filling p)),
      s.Compatible → s.Mark p B v → B.SmoothConfig ⊤ z → (s.equation p).operator B z = 0 →
      SmallEnergyOn (s.equation p) B z L ε ((s.glue p).tube.range ∪ Set.range (s.glue p).right) →
      ∀ w : DiskBundle,
        ‖(s.equation p).Fplus B z.A ((s.glue p).right w)‖ +
        ‖(s.equation p).Fminus B z.A ((s.glue p).right w)‖ ≤ δ :=
  SeamRestriction.cap_small L hδ

end Yamabe.Localization.Seam

end

end OAI
