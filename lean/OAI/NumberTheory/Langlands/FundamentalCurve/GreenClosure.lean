module

public import OAI.NumberTheory.Langlands.Green
import OAI.NumberTheory.Langlands.GreenAssembly
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidContactClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.MomentClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsAPI.SlotsAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrefixProof

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem greenTheory : GreenTheory := by
  exact @GreenTheory.assemble
    contactTheory
    momentTheory
    artinLevelAPI
    HaveTapeTransfer.proved
    modesTheory
    waveTheory
    Jet.SetupAPI.proved
    SlotsAPI.proved
    Arith.HaveTiltTrick.proved
    Arith.SlopeTensor.proved
    Arith.TotalOnKit.proved
    Arith.PrefixKit.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
