module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XExponential
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

theorem FibreConnectivity.assemblyStep [Analytic.Connectivity] : FibreConnectivity :=
  fun X _ => Analytic.Connectivity.connected X

end OAI.NumberTheory.Transcendence.AGp
