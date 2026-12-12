module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Curve
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.Topology.KrullDimension

/-! # Geometric inputs for curves and specialization -/

public section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

class QConnectivity : Prop where
  anal (X : SchFT qbar) :
    ConnectedSpace X.X ↔ PathConnectedSpace (X.pt qfiber)
  geo (X : SchFT qbar) :
    ConnectedSpace X.X ↔ GeometricallyConnected X.π

class QDimension : Prop where
  irred (X : SchFT qbar) [Smooth X.π] [ConnectedSpace X.X] :
    IrreducibleSpace X.X
  dim (X : SchFT qbar) [Smooth X.π] [ConnectedSpace X.X]
      (h : ∀ x, X.π.rdim x = 1) :
    topologicalKrullDim X.X = 1

end OAI.NumberTheory.Transcendence.MixedTate
