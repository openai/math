module

public import OAI.NumberTheory.Transcendence.Geo.Limit.SnPairSpec
public import OAI.NumberTheory.Transcendence.Groups.Lie.Theory
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Arithmetic
import OAI.NumberTheory.Transcendence.Geo.Limit.SNC
import OAI.NumberTheory.Transcendence.Groups.Lie.Generate
import OAI.NumberTheory.Transcendence.MixedTate.Nori.ArithmeticProof
import OAI.NumberTheory.Transcendence.Proofs.GeometricComparisons
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-! # Comparison And Curve Periods -/

public section

theorem OAI.NumberTheory.Transcendence.Groups.TangentTheory.assembled :
    OAI.NumberTheory.Transcendence.Groups.TangentTheory :=
  @OAI.NumberTheory.Transcendence.Groups.TangentTheory.assemblyStep

theorem OAI.NumberTheory.Transcendence.Spread.SnPairSpread.assembled :
    OAI.NumberTheory.Transcendence.Spread.SnPairSpread :=
  @OAI.NumberTheory.Transcendence.Spread.SnPairSpread.assemblyStep

theorem OAI.NumberTheory.Transcendence.MixedTate.ArithmeticData.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.ArithmeticData :=
  @OAI.NumberTheory.Transcendence.MixedTate.ArithmeticData.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.Comparison.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.EmptyNatural.assembled)
    (@OAI.NumberTheory.Transcendence.GmPeriodDlog.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.ArithmeticFactor.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.ArithmeticFactor :=
  @OAI.NumberTheory.Transcendence.MixedTate.ArithmeticFactor.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.Comparison.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.EmptyNatural.assembled)
    (@OAI.NumberTheory.Transcendence.Spread.BasicFacts.assembled.{0})
    (@OAI.NumberTheory.Transcendence.Cell.ForgetToQ.assembled)
