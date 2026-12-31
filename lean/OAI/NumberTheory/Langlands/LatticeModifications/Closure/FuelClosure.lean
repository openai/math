module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Zoning
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Cup.Slim
import OAI.NumberTheory.Langlands.AG.Concrete.HeightBaseClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.GD.TileClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.SignClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rainbows
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Forge.CordonBelt
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rate
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure

/-! # Fuel / pressure hypothesis dictionary closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure
open Wall AG PressureRoots
open scoped AG.Concrete LatticeModifications.Concrete
open Crewed

attribute [local instance]
  ampleAPI GD.tileAPI screenAPI landAPI climateAPI deltaAPI airAPI Shape.rateAPI_closed

variable {R : Roster} {S : Shape R} {A : Ordnance S}

theorem fuelLaw (g : A.Armed) (X : A.Rig) : X.FuelLaw := by
  exact X.fuelLaw (rainbows S) (fun h => (Shape.SignLaw.pqp h).charted) g

theorem zoned (g : A.Armed) (f : A.Forge) {ν} (v : A.D.Balanced ν) (X : A.Rig) :
    Zoned X ((A.belt ν).crop X) := by
  exact (f.cordon v).zoned g

theorem generic_iff_top (X : A.Rig) (x : X.farm.special.space.Pt) :
    IsMin x ↔ HasDim x (X.O.fdim S.dim) := by
  rw [Layer.fdim, X.O.overhead_eq]
  refine ⟨fun h => ?_, Cup.top_min (X.nice.climate.dim_sp X.nice.pure)⟩
  rw [HasDim, dimBound_natCast]
  exact_mod_cast X.nice.climate.pure_sp X.nice.pure x h

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
