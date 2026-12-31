module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.PassPhase.PostProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.Post
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure

/-! # Closure: LevelPostAPI -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

theorem LevelPostAPI.proved : LevelPostAPI := by
  have := Arith.HaveTiltTrick.proved
  have := HaveTapeTransfer.proved
  have := modesTheory.{0}
  have := waveTheory.{0}
  apply PassPhase.levelPostAPI
  intro B _ G J _ _ _ _ _ _ _ _ _ _ r t l m h f
  exact h.quotient_full f

end OAI.NumberTheory.Langlands.FundamentalCurve
