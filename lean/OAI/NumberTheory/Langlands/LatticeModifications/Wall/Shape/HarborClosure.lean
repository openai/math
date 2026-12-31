module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.SkinAPI.Skin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Peak
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SectorPeak
import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.WP.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PierClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.BatanClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TrimClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.FiberClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ResolutionClosure
import OAI.NumberTheory.Langlands.AG.Concrete.WPChowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PeakBare
import OAI.NumberTheory.Langlands.PeakResult
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.SkinProof

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space
open scoped AG.Concrete
open scoped LatticeModifications.Concrete

attribute [local instance] angleLawTheorem

variable {R : Roster} (S : Shape R)

theorem veranda_closed : S.Veranda := by
  exact veranda S

attribute [local instance] veranda_closed

theorem skinAPI_closed [Good (pt R.k)] [ChernAPI R.k] : S.SkinAPI := by
  exact skinAPI S

attribute [local instance] skinAPI_closed

theorem bareAPI_closed [Good (pt R.k)] : S.BareAPI := by
  exact bareAPI

theorem sectorPeakAPI_closed [Good (pt R.k)] [ChernAPI R.k] : S.SectorPeakAPI := by
  exact sectorPeakAPI

attribute [local instance] sectorPeakAPI_closed

theorem peakAPI_closed [Good (pt R.k)] : S.PeakAPI := by
  exact peakAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.Shape.veranda_closed
  Wall.Shape.skinAPI_closed
  Wall.Shape.bareAPI_closed
  Wall.Shape.sectorPeakAPI_closed
  Wall.Shape.peakAPI_closed
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
