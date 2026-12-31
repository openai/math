module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Rays
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Beam
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.RayCross

/-!
The waves and rods theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

public theorem rayTheorem (engine : Kernel.Engine) : RayTheorem := by
  intro D _ _ _ _ _ E G _ _ _ _ _ _ F c d h
  obtain ⟨S⟩ := Sector.nonempty D
  exact ⟨_, h.rays, h.peak engine, _, S.beam_wave h, S.beam_rods h h.rays.symmetry⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
