module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.BoardGoal
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.RecordEnd
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Reseed
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.MatineeClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open ArithmeticShtukas

theorem noEncore : NoEncore := by
  apply ending
  · exact matinee
  · exact Detect.Signal.reseed

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
