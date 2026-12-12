module

public import OAI.NumberTheory.Transcendence.Curves.Scheme.Paths
public import OAI.NumberTheory.Transcendence.Curves.Scheme.ComponentSpec
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
import OAI.NumberTheory.Transcendence.Curves.Scheme.Generation
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-! # Curve path generation: assembly -/

namespace OAI.NumberTheory.Transcendence.Curves
open AlgebraicGeometry Analytic

public theorem CurvePathGeneration.assemblyStep [CurveComponents] [Connectivity] :
    CurvePathGeneration :=
  curvePathGeneration
    (fun f _ => f.hom.isLocalHomeomorph_an f.over)
    (fun X _ => CManifold.lpc (X.π.An _))
    (fun X _ => Connectivity.dense_rat X _)

end OAI.NumberTheory.Transcendence.Curves
