module

public import OAI.NumberTheory.Langlands.GRH
import OAI.NumberTheory.Langlands.HeckeLFunctions.PicardGRH
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Trace
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FieldAPIClosure
import OAI.NumberTheory.Langlands.GlobalTateClosure
import OAI.NumberTheory.Langlands.ExplicitResidue

/-!
# Unitary GRH: closure via Picard
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open FundamentalCurve

theorem unitaryGRH : UnitaryGRH := by
  let := globalTate
  let := EulerData.residueTheory
  let := HaveTower.proved
  let := haveWave
  let := havePicardTrace
  let := Wave.fieldAPI
  exact picard_unitaryGRH

end OAI.NumberTheory.Langlands.HeckeLFunctions
