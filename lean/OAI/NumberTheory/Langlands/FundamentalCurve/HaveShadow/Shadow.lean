module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.ConsoleClose
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveExtraScores.Extra
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveManyScalars.Field
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveScalarClosure.FieldAlg
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompression.Compression
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWindowDepth.Window
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem HaveShadow.proved : HaveShadow := by
  exact @HaveShadow.mk HaveLevelScores.proved
    HaveExtraScores.proved
    HaveManyScalars.proved
    HaveScalarClosure.proved
    HaveSupply.proved
    HaveCompression.proved
    HaveWindowDepth.proved
    HaveSpot.proved
    Shadow.haveConsole
