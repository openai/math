module

public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.RatPt
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Connectivity comparison — assembly interface
-/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Analytic

class Connectivity : Prop where
  connected {S : Scheme.{0}} (X : SFT S) [GeometricallyConnected X.π] (s : S.pt ℂ) :
    ConnectedSpace (X.pt s)
  preconn_iff {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k) (s : (Sp k).pt ℂ) :
    PreconnectedSpace (X.pt s) ↔ PreconnectedSpace X.X
  conn_iff {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k) (s : (Sp k).pt ℂ) :
    ConnectedSpace (X.pt s) ↔ ConnectedSpace X.X
  dense_rat {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k) (s : (Sp k).pt ℂ) :
    DenseRange (X.ratMap s)

end OAI.NumberTheory.Transcendence.Analytic
