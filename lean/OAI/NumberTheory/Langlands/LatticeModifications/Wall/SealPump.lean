module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pump
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Spout
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Air
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Drift
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.SealGloss
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PlumbClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.Concrete.AnchorClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ClosureCanopy
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureArm
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureBuild
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crown
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Dry

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open scoped Concrete AG.Concrete
open Watermark

attribute [local instance]
  Axle.axleLaw plumbAxleLaw
  Shape.canopyAPI_closed armAPI Shape.bedAPI_closed buildAPI
  crownAPI landAPI plateauAPI screenAPI

theorem pumpAPI {R : Roster} (S : Shape R) : PumpAPI S := by
  have := AG.chowField R.k R.p
  exact pump ⟨pixel S, Badge.full_plumb⟩ (Layer.dry S) (tall bare breathing) reusable

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
