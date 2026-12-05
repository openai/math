module
public import OAI.Yamabe.Localization.CylinderSurgery
public import OAI.Yamabe.Localization.ExteriorConditions
public import OAI.Yamabe.Localization.TorusAnnulus
public import OAI.Yamabe.Localization.DetectionBounds
import OAI.Yamabe.Localization.SmoothEstimates

namespace OAI

/-!
Estimates for the coupled exterior and cap problems imply compactness and freeness for the
boundary problems.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Yamabe.Localization.Seam.PairEstimates

open Filter Topology

public theorem production {A C L η : ℝ} (eff : Energy.EstimateConstants A C L η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∀ᶠ R in atTop,
      ∀ s b E e t, Energy.Small η E e t → E ≤ Real.exp (-R) →
        Surgery s b A C E e t → Holonomy.ExteriorHolonomy s.exteriorOrientation b R s.exteriorCollar → ExteriorConditions s ρ ε := by
  filter_upwards [self_mem_nhdsWithin, safety eff] with ρ pos safe
  intro ε hε
  filter_upwards [safe ε hε] with R ok
  intro s b E e t small tiny surgery hol
  have clamp := clampOK surgery
  refine ⟨clamp, ?_, ?_⟩
  · intro ext inst sector
    obtain ⟨p, φ, label⟩ := exists_label
    let P : PairedProblem := ⟨s, ext, p, φ, ρ, pos, surgery.compatible, clamp, inst, sector, label⟩
    exact (ok P rfl b E e t small tiny surgery hol).exterior
  · intro ext inst sector p φ label
    let P : PairedProblem := ⟨s, ext, p, φ, ρ, pos, surgery.compatible, clamp, inst, sector, label⟩
    exact (ok P rfl b E e t small tiny surgery hol).transmissionCompactness

end Yamabe.Localization.Seam.PairEstimates

end OAI

namespace OAI

set_option autoImplicit false

open Filter Topology

namespace Yamabe.Localization.Seam

/-- On a stage whose exterior geometry satisfies the localization and
corridor hypotheses, verification of guarded compactness/freeness and
cap proximity required for the count. -/
public theorem production {A C L η : ℝ} (eff : Energy.EstimateConstants A C L η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∀ᶠ R in atTop,
      ∀ s b E e t, Energy.Small η E e t → E ≤ Real.exp (-R) →
        Surgery s b A C E e t → Holonomy.ExteriorHolonomy s.exteriorOrientation b R s.exteriorCollar → ExteriorConditions s ρ ε :=
  PairEstimates.production eff

end Yamabe.Localization.Seam

end OAI
