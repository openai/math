module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Common
import OAI.NumberTheory.Langlands.EN.AtlasClosure
import OAI.NumberTheory.Langlands.Arrows.AtlasClosure
import OAI.NumberTheory.Langlands.Win.WinRoomProof
import OAI.Geometry.Langlands.RecognitionClosure
import OAI.NumberTheory.Langlands.LMS.AtlasClosure
import OAI.NumberTheory.Langlands.Arrows.Scene.ArrowClosure
import OAI.NumberTheory.Langlands.AR.FillClosure
import OAI.NumberTheory.Langlands.LMS.ColumnClosure
import OAI.NumberTheory.Langlands.SatProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom.CalcClosure
import OAI.NumberTheory.Langlands.AR.BuilderClosure
import OAI.NumberTheory.Langlands.LMS.Stage.RulerClosure
import OAI.NumberTheory.Langlands.LMS.GridClosure
import OAI.NumberTheory.Langlands.EN.LiftUltraClosure
import OAI.NumberTheory.Langlands.EN.UltraClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Closure
import OAI.NumberTheory.Langlands.Arrows.AtlasPrismClosure

/-!
# Common inputs for reel construction
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn

open Geometry.Langlands

public theorem common : Common := by
  exact {
    emitter := EN.emAtlasTheorem
    atlas := Arrows.atlasTheorem
    room := Win.roomAPI
    recognition := recognitionAPI
    atlasTheory := LMS.atlasTheory
    lift := Arrows.Scene.liftTheorem
    fill := AR.fillTheorem
    column := LMS.columnTheorem
    sat := AR.satAPI
    calcThm := Thick.Loom.calcTheorem
    builder := AR.builderAPI
    ruler := LMS.Stage.haveRuler
    grid := LMS.haveGrid
    liftUltra := EN.liftUltraAPI
    ultra := EN.ultraResults
    shop := Solar.shopAPI
    prism := Arrows.atlasPrismTheorem
  }

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
