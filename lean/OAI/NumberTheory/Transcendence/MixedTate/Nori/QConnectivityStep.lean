module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.QGeometry
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity

/-! # Analytic connectivity over Qbar -/

open AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.MixedTate

public theorem QConnectivity.assemblyStep [Betti.AnRegular] : QConnectivity where
  anal X := by
    have := (X.bettiRegular qfiber).slc
    rw [pathConnectedSpace_iff_connectedSpace, X.connected_complex_pt_iff]
  geo X := X.π.geometricallyConnected_iff_of_algClosed.symm

end OAI.NumberTheory.Transcendence.MixedTate
