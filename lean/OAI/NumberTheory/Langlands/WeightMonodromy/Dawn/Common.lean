module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom.CalcBuild
public import OAI.NumberTheory.Langlands.WeightMonodromy.StockLift

/-!
# Common theorem inputs for reel builders
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn

open Geometry.Langlands

open EN Arrows

class Common : Prop where
  emitter : EmAtlasTheorem
  atlas : AtlasTheorem
  room : Win.RoomAPI
  recognition : RecognitionAPI.{0}
  atlasTheory : LMS.AtlasTheory
  lift : Scene.LiftTheorem
  fill : AR.FillTheorem
  column : LMS.ColumnTheorem
  sat : AR.SatAPI
  calcThm : Thick.Loom.Calc
  builder : AR.BuilderAPI
  ruler : LMS.Stage.HaveRuler.{0,0}
  grid : LMS.HaveGrid.{0,0}
  liftUltra : LiftUltraAPI
  ultra : UltraResults
  shop : ShopAPI
  prism : AtlasPrismTheorem

namespace Common

attribute [scoped instance 100] emitter atlas room recognition atlasTheory lift fill column
  sat calcThm builder ruler grid liftUltra ultra shop prism

end Common

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
