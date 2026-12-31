module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fort
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure
import OAI.NumberTheory.Langlands.AG.WP.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Plain
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger.CodaBase
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger.Low
import OAI.NumberTheory.Langlands.AG.Concrete.HeightBaseClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ascend
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crown
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScan
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.LiftClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.LinkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Mat
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteProof
import OAI.NumberTheory.Langlands.EigerWatch
import OAI.NumberTheory.Langlands.EigerWheel

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger

variable {R : Roster}

open AG
open scoped AG.Concrete
attribute [local instance] chartedAPI landAPI ascendAPI crownAPI scanAPI screenAPI
open scoped LatticeModifications.Concrete
open Round

public theorem fortAPI_closed (S : Shape R) : FortAPI S := by
  have := floatAPI R.toGround
  have := vistaAPI_closed S
  have := terrainAPI (S := S)
  have := loftAPI_closed S
  have := lensAPI (S := S)
  have := scopeAPI (S := S)
  have := Telescope.radialAPI (S := S)
  have := aeroKitAPI (S := S)
  have := Ordnance.floorAPI (S := S)
  have := spireAPI (S := S)
  exact Ordnance.fortAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger
