module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Poster
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Targeting
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.CatalogValid
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.CaptureRide

/-! Poster from marker laws. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open Var Spindle ED Torsion Code
set_option autoImplicit false

theorem poster [Division] [TorsionData] [Phases] [UnaryLaws] [PhaseLaws] [TorsionLaws]
    [Degree.EnergyAPI.{0}] [Random.API] [SwayLaw] [MixtureLaw]
    [LightingLaw] [TargetLaw] : Poster where
  finish hw l b change load := by
    obtain ⟨Λ,_,τ,I,U,_,_,_,hc,hr⟩ := b.born _ (catalog_valid hw change) load
    obtain ⟨_,_,cloud,target⟩ := capture_ride hr hw b hc
    exact ⟨Λ,_,τ,_,U.prod UFrame.omega,inferInstance,_,_,cloud,
      LightingLaw.marks cloud (TargetLaw.lit hw l cloud.1 target)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
