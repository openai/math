module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Platform
import OAI.NumberTheory.Langlands.FundamentalCurve.PlatformAssembly
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveTimetable.Timetable
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabCompat.StabCompat
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  HaveTimetable.proved HaveStabCompat.proved artinLevelAPI

public theorem HavePlatform.proved : HavePlatform := by
  exact { platform T := assemblePlatform T }

end OAI.NumberTheory.Langlands.FundamentalCurve
