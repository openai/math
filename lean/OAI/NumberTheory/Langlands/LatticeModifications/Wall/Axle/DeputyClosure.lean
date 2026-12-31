module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DeputyLaw.Deputy
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TapClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Geometry
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Meadow
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Radio
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TubeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Cabin

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Shape

public theorem deputyLaw {R : Roster} (S : Shape R) : DeputyLaw S := by
  have : WingIsolation R := wingIsolationTheorem R
  have : ChartDimAPI R.k := chartDim _
  have : TapLiftAPI R.k := AG.Concrete.hasTapLiftAPI _
  have : ChartedNormalizationAPI R.k := AG.Concrete.hasChartedNormalizationAPI _
  have : RoofLaw R.toGround := roofs _ (Ground.meadow_perfectQP _)
  have : IrisLaw R := iris R
  have : FlightLaw S := realized S
  have : TubeAPI := tubeAPI
  have : RadioLaw S := broadcastLaw S
  have : CabinLaw S := cabin S
  exact Takes.deputy takes

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
