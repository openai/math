module

public import OAI.Yamabe.Localization.CylinderSurgery
public import OAI.Yamabe.Localization.ExteriorConditions
public import OAI.Yamabe.Localization.TorusAnnulus
public import OAI.Yamabe.Localization.DetectionBounds
import OAI.Yamabe.Localization.SmoothEstimates

/-!
Compactness and gauge control for the exterior and transmission problems at a fixed filling
index.
-/

namespace OAI

set_option synthInstance.maxSize 4096

namespace Yamabe.Localization.Seam.PairEstimates

open Filter Topology

public theorem _root_.OAI.Yamabe.Localization.Seam.production (j : ℕ) {A C L η : ℝ}
    (eff : Energy.EstimateConstants A C L η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∀ᶠ R in atTop,
      ∀ (s : CountTransfer) b E e t, s.index = j → Energy.Small η E e t → E ≤ Real.exp (-R) →
        Surgery s b A C E e t → Holonomy.ExteriorHolonomy s.exteriorOrientation b R s.exteriorCollar → ExteriorConditions s ρ ε := by
  filter_upwards [self_mem_nhdsWithin, safety j eff] with ρ pos safe
  intro ε hε
  filter_upwards [safe ε hε] with R ok
  intro s b E e t idx small tiny surgery hol
  have clamp := clampOK surgery
  refine ⟨clamp, ?_, ?_⟩
  · intro ext inst sector
    obtain ⟨p, φ, label⟩ := exists_label s
    let P : PairedProblem := ⟨s, ext, p, φ, ρ, pos, surgery.compatible, clamp, inst, sector, label⟩
    exact (ok P rfl idx b E e t small tiny surgery hol).exterior
  · intro ext inst sector p φ label
    let P : PairedProblem := ⟨s, ext, p, φ, ρ, pos, surgery.compatible, clamp, inst, sector, label⟩
    exact (ok P rfl idx b E e t small tiny surgery hol).transmissionCompactness

end Yamabe.Localization.Seam.PairEstimates

end OAI
