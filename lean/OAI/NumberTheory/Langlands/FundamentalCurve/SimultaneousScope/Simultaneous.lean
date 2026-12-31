module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SimultaneousScope
import OAI.NumberTheory.Langlands.FundamentalCurve.SimultaneousProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Slot
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelPostAPI.Post
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure

/-! # Closure: SimultaneousScope -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

theorem SimultaneousScope.proved : SimultaneousScope := by
  have := Jet.SlotAPI.proved
  have := Jet.SetupAPI.proved
  have := PNT.primeTheorem
  have := Arith.HaveTiltTrick.proved
  have := HaveSimultaneous.proved
  have := TapeMap.PhaseAPI.proved
  have := LevelSourceAPI.proved
  have := LevelPostAPI.proved
  have := haveSC
  exact simultaneousScope

end OAI.NumberTheory.Langlands.FundamentalCurve
