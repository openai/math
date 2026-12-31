module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LieClarity.PointLieClarity
public import OAI.NumberTheory.Langlands.FundamentalCurve.Weather.Gamut
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointForecast
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.LevelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness

/-! Spectrum at Lie level, from clarity. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

/-- Group proof ingredients for convenience. -/
class LieRange : Prop extends HaveTiltTrick, Forecast, Jet.SetupAPI, HavePointCore,
    HaveRestricts, ClearAPI

variable [LieRange]
    {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G}
    {t : Tape B.P (1/50)} {l : t.Label G}

attribute [local instance] Forecast.totalKit

theorem lie_weather (full : t.Full) (ph : l.Phase m) : Weather l m.sample :=
  Forecast.law (ph.slotSetup full) (fun _ ↦ ph.firm)

variable (level : m.IsLevel)
include level

theorem lie_bright : m.D.Bright := by
  obtain ⟨_,_,f,p⟩ := level.exists_witness
  exact (lie_weather f p).bright

theorem lie_separated : m.D.Separated := by
  obtain ⟨_,_,f,p⟩ := level.exists_witness
  have h := lie_weather f p
  exact h.bright.separated_of_shells (h.shells h.hasTape)

theorem lie_structured [LieClarity] : m.D.Structured := by
  have b := lie_bright level
  have s := lie_separated level
  have c (x) := b.rings_iff.mp (LieClarity.rings level s x)
  exact ⟨s,b.wspLaws c,c⟩

omit level in
theorem lieSpectrum [LieClarity] [TransitionAPI] : HaveLieSpectrum where
  structureLie h := lie_structured h
  quotient lm ln tr := by
    obtain ⟨_,_,f,p⟩ := lm.exists_witness
    exact (lie_weather f p).quotient (tr.quotient lm ln)
      (tr.isProperMap.isCompact_preimage isCompact_singleton)
      (lie_structured lm) (lie_bright ln) (lie_separated ln)

end OAI.NumberTheory.Langlands.FundamentalCurve
