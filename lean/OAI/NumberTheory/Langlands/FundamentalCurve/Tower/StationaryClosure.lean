module

public import OAI.NumberTheory.Langlands.BlochKato.TP.HasStill.StationaryAPI
public import OAI.NumberTheory.Langlands.LevelHeight
public import OAI.NumberTheory.Langlands.ED.Closure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
import OAI.NumberTheory.Langlands.BlochKato.TP.Stationary.CM
import OAI.NumberTheory.Langlands.BlochKato.TP.Stationary.Extract
import OAI.NumberTheory.Langlands.CFT.GlobalClosure
import OAI.NumberTheory.Langlands.PNT.ClosureIndex
import OAI.NumberTheory.Langlands.LocalTateClosure
import OAI.NumberTheory.Langlands.GlobalTateClosure
import OAI.Analysis.Langlands.Pontryagin
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.SpectralPackage

/-! # Stationary spare -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Analysis.Langlands HeckeLFunctions

open scoped ED.Standard
open BlochKato.TP

public theorem still {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] :
    HasStill T.heightRep := by
  have := localTate
  have := globalTate
  have := PNT.indexBound
  have := CFT.globalFormation
  obtain ⟨E, _, _, χ, u, ord, ht⟩ := Stationary.witness pontryaginAPI
  have := HaveHarmonic.proved
  let ι := ClosureHom.of (algebraMap ℚ E)
  exact Stationary.extract ι χ ht ((T.spectralPackage.field ι).hecke χ u) ord

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
