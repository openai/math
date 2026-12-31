module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WaveAPI.WaveProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LensAPI.LensProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PanoramaProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Swell
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EaselProof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.GaleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesCrossClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SmokeClosure

/-! Full incidence cycle package for wall exchange.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open Wall AG
open scoped AG.Concrete

attribute [local instance] Ground.basisTheorem angleLawTheorem sageExchange

variable (R : Roster)

public section

@[scoped instance]
theorem waveAPI : WaveAPI R := by
  exact WaveAPI.make R (swell R)

@[scoped instance]
theorem lensAPI : LensAPI R := by
  exact LensAPI.make R

@[scoped instance]
theorem panoramaAPI : PanoramaAPI R := by
  have := smokeAPI R
  exact panoramic R

@[scoped instance]
theorem flashAPI : FlashAPI R := by
  exact FlashAPI.make R

end
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
