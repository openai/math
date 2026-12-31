module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Prep
public import OAI.NumberTheory.Langlands.LatticeModifications.StageAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Image

import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Cut
import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Spray
import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Sweep
import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Festival
public import OAI.NumberTheory.Langlands.Digit.ShellAPI

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Compression ArithmeticIntersections.Reel

universe u

theorem Rates.StageAPI.proved
    [GenericKit.{0}] [VelocityKit.{0}] [LMS.CompletionTheory.{0}]
    [SnapshotAPI] [ImageAPI] [FeedbackKit]
    [ShellAPI] [ThermalNaturalAPI] [FiniteAPI] [ReadAPI] [ActAPI]
    [PlayedAPI] [Digit.ShellAPI] :
    Rates.StageAPI.{u} := by
  have := Crop.PrepAPI.proved
  have := Crop.KnifeAPI.proved
  have := Crop.StuntAPI.proved
  exact ⟨Crop.sweep_law,Crop.blades⟩

end OAI.NumberTheory.Langlands.LatticeModifications
