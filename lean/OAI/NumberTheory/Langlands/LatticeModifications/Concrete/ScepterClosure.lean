module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Spectrum
import OAI.NumberTheory.Langlands.LatticeModifications.CrystallineClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.HearthClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PlazaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Throne
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cornea
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Precipitation
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.HomeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crown
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScan
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TempleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.ClosureWrap

/-! # Scepter -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open AG Wall
open scoped AG.Concrete

attribute [local instance]
  chartedAPI crownAPI landAPI screenAPI scanAPI wrapAPI

theorem scepter {R : Roster} [R.Valid] [Subsingleton R.I]
    {S : Shape R}
    {A : Ordnance S} (a : A.Armed) (b : A.Body) (p : A.D.Portrait) :
    A.Scepter b := by
  have := chowField R.k R.p
  have := irisAPI S
  have : S.Weather := weather
  exact @Ordnance.Palace.scepter _ _ _ a b _ _ p (fun C => detects_sheltered C)

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
