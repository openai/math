module

public import OAI.NumberTheory.Langlands.LatticeModifications.StageAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.StageAPI.CropClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.Digit.ShellClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.SnapshotClosure

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections

universe u

theorem Rates.StageAPI.closed [GenericKit.{0}] [VelocityKit.{0}] [LMS.CompletionTheory.{0}] :
    Rates.StageAPI.{u} := by
  have := Campus.Close.feedbackKit
  have := ShellProof.shellAPI
  have := ShellProof.playedAPI
  have := Compression.Closure.thermalNaturalAPI
  have := Compression.Closure.finiteAPI
  have := Compression.Closure.readAPI
  have := Compression.Closure.actAPI
  have := Digit.shellAPI
  have := Reel.snapshotAPI
  have := Reel.imageAPI
  exact Rates.StageAPI.proved

end OAI.NumberTheory.Langlands.LatticeModifications
