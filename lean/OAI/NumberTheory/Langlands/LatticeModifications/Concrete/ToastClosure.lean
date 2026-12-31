module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Cater
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.AG.Concrete.Closure

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.TrayProof
import OAI.NumberTheory.Langlands.LatticeModifications.Shoulder
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Cup.Closure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.BatanClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesCrossClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VaporClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PairShape
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BodyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Belt
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rate

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open Wall
open scoped AG.Concrete

@[scoped instance]
public theorem cateringAPI {R : Roster} {S : Shape R} (r : S.Rattle) : r.CateringAPI := by
  have := angleLawTheorem R
  have := S.rateAPI_closed
  have := S.bedAPI_closed
  have := S.hingeAPI_closed
  have := AG.chartedAPI R.k
  have : r.ToastAPI := Shape.Rattle.tray r Shape.arborLaw
    (fun _ => (pair.fst_shape ..).2.2)
    (fun _ => (pair.fst_shape ..).2.1)
    (fun z m hm => uGear.shoulder _ _ _ _ _ _ _ _ (z.roomOld m) (z.roomNew m) hm
      (pair.fst_shape ..).1 (pair.fst_shape ..).2.2)
  exact r.catering

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
