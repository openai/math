module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Engine
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Grow
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Markets
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Lenses
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Motor.Winding

/-!
# Infinitesimal rotations: closure

U12.1-3, common tool for both kinds of place.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel


open Rotor

theorem engine : Engine := by
  intro D _ _ _ _ G _ _ _ _ _ _ K E d h ord ha recov rad
  have g : K.Good E := ⟨h,ord⟩
  exact Motor.gear rad.nonneg (grow (markets g ha recov) (lenses g rad))

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel
