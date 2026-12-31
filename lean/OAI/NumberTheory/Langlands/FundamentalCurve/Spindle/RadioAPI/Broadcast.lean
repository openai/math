module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.RadioAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Single
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.AirPlay

/-!
# Conclusion: radio from port calculus
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


theorem RadioAPI.from_ports [PortAPI] : RadioAPI where
  realize p := by
    obtain ⟨t⟩ := transceiver p
    refine ⟨t.mixes,?_⟩
    intro _ _ _ _ _ e band h v
    exact airplay t.dockLaw t.continuous t.unit v (fun i => t.single _ (h i))

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
