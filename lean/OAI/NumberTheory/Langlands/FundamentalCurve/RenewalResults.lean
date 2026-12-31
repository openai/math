module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalBesselAPI
public import OAI.NumberTheory.Langlands.Prices
public import OAI.NumberTheory.Langlands.Floor
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSaturationAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalVerticalAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeLiftAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerAPI.RenewalRunnerAPI
public import OAI.NumberTheory.Langlands.HeightActionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.BesselEstimate

/-!
# Renewal theorems

This file collects statements to specialize to standard elliptic division.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections ED

variable [Division]

section
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)

/-- Bessel report for the horizontal height representation. -/
abbrev BesselEstimate (close : Bool) (f : Profile G) : Prop :=
  BesselReport l (m.heightRep s close) f

/-- Bessel and well-posedness at one level. -/
structure BesselLevel : Prop where
  floor : DanceFloor m
  law (close : Bool) : m.D.HeightLaw s close
  prices : l.Prices m
  estimate (close : Bool) (f) : l.RegularLSC f → BesselEstimate l m s close f

end

/-- Renewal package including Bessel. All levels here are Lie.
Fixed and saturation use EC; Bessel just `RunSetup` and valid scalar. -/
structure RenewalResults : Prop where
  runner : RunnerAPI
  vertical : VerticalAPI
  parade : ParadeAPI
  pennant : PennantAPI
  horizontal : ParadeLiftAPI
  bessel
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      [R.NeutralTensor]
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      (h : l.RunSetup m) (hs : s.Valid) :
    BesselLevel l m s
  fixed : FixedAPI
  saturation : SaturationAPI

end OAI.NumberTheory.Langlands.FundamentalCurve
