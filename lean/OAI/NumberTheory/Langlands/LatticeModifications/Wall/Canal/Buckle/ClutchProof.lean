module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Clutch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.GlowAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PointMarkerAPI.PointLift
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedLocal

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle.Dark
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle.Lit
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.ClearProof

/-!
# Label separation by simultaneously readable dye pairs and invariant bits
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle

open AG AG.Space

open Filter

theorem clutch (R : Roster) [ReelBase R] [Subsingleton R.I] [R.Valid] [Lamp.GlowAPI R]
    [BasicMarkAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E]
    [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E] :
    Clutch R where
  separates hO hp p i := by
    have := clearSky (R := R)
    obtain ⟨κ, _, f, hf, darkSep⟩ := dark hO p
    obtain ⟨a, litSep⟩ := lit hO hp p i
    refine ⟨a, ?_⟩
    filter_upwards [litSep] with q h lo b t ht δ
    obtain ⟨μ, _, x, y, hw, sep⟩ := h lo b t ht δ
    refine ⟨μ, inferInstance, x, y, κ, inferInstance, f, hw, hf, ?_⟩
    intro u d e eq bi
    by_cases hu : Dark u
    · exact darkSep u hu d e bi
    · obtain ⟨v, rfl⟩ := Canal.bright u hu
      exact sep v d e eq

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle
