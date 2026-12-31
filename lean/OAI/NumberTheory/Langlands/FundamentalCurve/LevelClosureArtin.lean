module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin

import OAI.NumberTheory.Langlands.FundamentalCurve.ArtinProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Artin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ArtinAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveHorizonFrob
import OAI.NumberTheory.Langlands.PNT.Hecke

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

private theorem need : Base.HaveArtinLabel :=
  Mixed.Finish.haveArtinLabel

public theorem artinLevelAPI : ArtinLevelAPI := by
  exact @artinLevelAPI_of Tape.Label.artinAPI need haveHorizonFrob Arith.haveGroupingKit

public theorem scalarLevelAPI : ScalarLevelAPI := by
  exact @scalarLevelAPI_of need PNT.primeTheorem

end OAI.NumberTheory.Langlands.FundamentalCurve
