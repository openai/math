module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Outlines
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Paint.Coat
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Dry
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.ShadeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PlumbClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.SealGloss
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Drift
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TapClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Geometry
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Meadow

/-!
# Uniform reservoir activation
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily

open AG Shape Axle

public theorem paints {R : Roster} (S : Shape R) : Paints S := by
  have := axleLaw S
  have := shadeLaw S
  have := plumbAxleLaw S
  have : WingIsolation R := wingIsolationTheorem R
  have : ChartDimAPI R.k := chartDim _
  have : TapLiftAPI R.k := AG.Concrete.hasTapLiftAPI _
  have : ChartedNormalizationAPI R.k := AG.Concrete.hasChartedNormalizationAPI _
  have : RoofLaw R.toGround := roofs _ (Ground.meadow_perfectQP _)
  have : IrisLaw R := iris R
  exact Paint.coat ⟨Watermark.pixel S, fun b z => b.full_plumb z⟩ (Layer.dry S) takes

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily
