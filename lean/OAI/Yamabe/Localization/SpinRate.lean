module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Localization.SpinRateDef
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Monopole.AlmostKahlerValid

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8

public section

/-! # Locality for tiny spin rate -/

namespace Yamabe.Localization.Holonomy
open scoped Yamabe.NormedInstances
open Manifolds Monopole
open Set

open Topology Filter
venues X E

variable {a a' : X → TwistedAlmostKahler E} {τ τ' : Solder X E4} {x : X} {v : E} {ε ε' : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem SmallSpinRateAt.mono (h : SmallSpinRateAt a τ x v ε) (hε : ε ≤ ε') :
    SmallSpinRateAt a τ x v ε' := by
  obtain ⟨σ, α, r, hp, ht, hd, ha⟩ := h
  exact ⟨σ, α, r, hp, ht, hd, ha.trans hε⟩

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
theorem SmallSpinRateAt.congr_of_eventuallyEq (h : SmallSpinRateAt a τ x v ε)
    (ha : a' =ᶠ[𝓝 x] a) (ht : τ' =ᶠ[𝓝 x] τ) :
    SmallSpinRateAt a' τ' x v ε := by
  obtain ⟨σ, α, r, hp, hr, hd, hα⟩ := h
  refine ⟨σ, α, r, hp.congr ?_ ?_ ha, ht.trans hr, hd, hα⟩
  · filter_upwards [ht] with y hy
    dsimp only [Solder.orient, Orientation.ofCLM]
    rw [hy]
  · filter_upwards [ht] with y hy
    dsimp only [Solder.metric]
    rw [hy]

end Yamabe.Localization.Holonomy

end
end
end OAI

namespace OAI

/-! # Locality for tiny spin rate -/

public section

noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Holonomy
open scoped Yamabe.NormedInstances
open Manifolds Monopole
open Set

open Topology Filter
venues X E

variable {a a' : X → TwistedAlmostKahler E} {τ τ' : Solder X E4} {x : X} {v : E} {ε ε' : ℝ}

end Yamabe.Localization.Holonomy

end

end

end OAI
