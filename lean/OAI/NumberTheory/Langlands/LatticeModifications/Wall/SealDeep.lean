module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deep
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Ebb
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.SealGloss
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Pilot
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.DriftClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PlumbClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureBuild
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Watermark

attribute [local instance]
  Axle.floatLaw Axle.driftLaw plumbAxleLaw buildAPI plateauAPI screenAPI

theorem deepWellAPI {R : Roster} (S : Shape R) : DeepWellAPI S := by
  exact ⟨fun {F C} s {_ _} => ebb (pixel S) C.pilot_bijective.surjective s⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
