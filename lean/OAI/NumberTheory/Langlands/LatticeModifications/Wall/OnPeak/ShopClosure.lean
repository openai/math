module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canonical
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shop
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.HeadwindClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Store
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.River
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.SlickProof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.HeightBaseClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WesterlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HarborProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TubeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonPairClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.LicensedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger.Low
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.AG.Cup.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.FiberClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure

/-!
# Activating peak samplers
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.OnPeak

open AG Space
open scoped AG.Concrete
open scoped LatticeModifications.Concrete
open CC Sampling

theorem shop {R : Roster} (S : Shape R) [Good (pt R.k)] : Shop S := by
  have := samplingChow R.toGround
  have := licensed R
  have := slick R.k
  have := R.basisTheorem
  have := R.meadowQPTheorem
  have := readingAPI
  have := motionAPI
  have := tubeAPI
  have := harborAPI
  have := westerlyLawTheorem
  have := headwind R
  have := Eiger.loftAPI_closed S
  have := S.peakGeoAPI_closed
  have honors : Lake.Honors (creditLicense R) :=
    fun _ _ h => ⟨h,fun _ _ => id⟩
  exact Lake.store (creditLicense R) honors buttonPairAPI Lake.flow

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.OnPeak
