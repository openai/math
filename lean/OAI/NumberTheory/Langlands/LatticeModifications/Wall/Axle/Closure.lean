module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Float
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.AnchorClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TapClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Geometry
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Meadow
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Radio
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TubeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.ShadeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Cabin
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Pivot
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Rack
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Preen

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Shape

theorem both {R : Roster} (S : Shape R) : AxleLaw S ∧ FloatLaw S := by
  have : WingIsolation R := wingIsolationTheorem R
  have : OrbitLaw S := Concrete.orbitLaw S
  have : ChartDimAPI R.k := chartDim _
  have : AnchorAPI R.k := AG.Concrete.hasAnchorAPI _
  have : TapAPI R.k := AG.Concrete.hasTapAPI _
  have : TapLiftAPI R.k := AG.Concrete.hasTapLiftAPI _
  have : ChartedNormalizationAPI R.k := AG.Concrete.hasChartedNormalizationAPI _
  have : RoofLaw R.toGround := roofs _ (Ground.meadow_perfectQP _)
  have : IrisLaw R := iris R
  have : GreenLaw R.k := greenLaw _
  have : FlightLaw S := realized S
  have : TubeAPI := tubeAPI
  have : RadioLaw S := broadcastLaw S
  have : ShadeLaw S := shadeLaw S
  have : CabinLaw S := cabin S
  have : PivotLaw S := pivotLaw
  have : BookLaw S := bookOnRack (fun b Z _ T => whisk (b := b) (Z := Z) T)
  exact ⟨axle_ok, float_ok⟩

public theorem axleLaw {R : Roster} (S : Shape R) : AxleLaw S := by
  exact (both S).1

public theorem floatLaw {R : Roster} (S : Shape R) : FloatLaw S := by
  exact (both S).2

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
