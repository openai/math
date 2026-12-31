module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.EmitAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.WashEmit
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI.GammaClosure

/-! Closure of EmitAPI. Depends on upstream closures. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections Arith FundamentalCurve

theorem EmitAPI.proved : EmitAPI := by
  have := ActiveTapeAPI.proved
  have := ChargeTensorAPI.proved
  have := HaveTiltTrick.proved
  have := GammaAPI.proved
  exact ⟨Backdrop.peelsSections_of_kilned⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
